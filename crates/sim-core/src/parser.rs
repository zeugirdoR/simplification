//! Recursive-descent mathematical expression parser & human-readable formatter.
//! Supports standard Sage/Python syntax (`^` or `**` for power, `+`, `-`, `*`, `/`,
//! `sqrt(...)`, `sin(...)`, `cos(...)`, `arccos(...)`, `exp(...)`, `log(...)`, `gp(a, b)`, etc.).

use crate::arena::{Arena, Node, NodeId, OpKind};

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Int(i64),
    Ident(String),
    Plus,
    Minus,
    Star,
    Pow,
    Slash,
    LParen,
    RParen,
    Comma,
}

fn tokenize(input: &str) -> Result<Vec<Tok>, String> {
    let mut toks = Vec::new();
    let bytes = input.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
        } else if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let val: i64 = input[start..i]
                .parse()
                .map_err(|e| format!("Invalid integer '{}': {}", &input[start..i], e))?;
            toks.push(Tok::Int(val));
        } else if b.is_ascii_alphabetic() || b == b'_' || b == b'?' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            toks.push(Tok::Ident(input[start..i].to_string()));
        } else if b == b'+' {
            toks.push(Tok::Plus);
            i += 1;
        } else if b == b'-' {
            toks.push(Tok::Minus);
            i += 1;
        } else if b == b'*' {
            if i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                toks.push(Tok::Pow);
                i += 2;
            } else {
                toks.push(Tok::Star);
                i += 1;
            }
        } else if b == b'^' {
            toks.push(Tok::Pow);
            i += 1;
        } else if b == b'/' {
            toks.push(Tok::Slash);
            i += 1;
        } else if b == b'(' {
            toks.push(Tok::LParen);
            i += 1;
        } else if b == b')' {
            toks.push(Tok::RParen);
            i += 1;
        } else if b == b',' {
            toks.push(Tok::Comma);
            i += 1;
        } else {
            return Err(format!("Unexpected character '{}' at byte {}", b as char, i));
        }
    }
    Ok(toks)
}

struct Parser<'a> {
    arena: &'a mut Arena,
    toks: Vec<Tok>,
    pos: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        if self.pos < self.toks.len() {
            let t = self.toks[self.pos].clone();
            self.pos += 1;
            Some(t)
        } else {
            None
        }
    }

    fn parse_expr(&mut self) -> Result<NodeId, String> {
        let mut lhs = self.parse_term()?;
        while let Some(tok) = self.peek() {
            match tok {
                Tok::Plus => {
                    self.next();
                    let rhs = self.parse_term()?;
                    lhs = self.arena.add2(lhs, rhs);
                }
                Tok::Minus => {
                    self.next();
                    let rhs = self.parse_term()?;
                    lhs = self.arena.sub2(lhs, rhs);
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_term(&mut self) -> Result<NodeId, String> {
        let mut lhs = self.parse_unary()?;
        while let Some(tok) = self.peek() {
            match tok {
                Tok::Star => {
                    self.next();
                    let rhs = self.parse_unary()?;
                    lhs = self.arena.mul2(lhs, rhs);
                }
                Tok::Slash => {
                    self.next();
                    let rhs = self.parse_unary()?;
                    lhs = self.arena.div2(lhs, rhs);
                }
                _ => break,
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<NodeId, String> {
        match self.peek() {
            Some(Tok::Minus) => {
                self.next();
                let inner = self.parse_unary()?;
                Ok(self.arena.neg(inner))
            }
            Some(Tok::Plus) => {
                self.next();
                self.parse_unary()
            }
            _ => self.parse_pow(),
        }
    }

    fn parse_pow(&mut self) -> Result<NodeId, String> {
        let base = self.parse_atom()?;
        if matches!(self.peek(), Some(Tok::Pow)) {
            self.next();
            let exp = self.parse_unary()?; // right-associative `a ^ -b` or `a ^ b ^ c`
            Ok(self.arena.pow(base, exp))
        } else {
            Ok(base)
        }
    }

    fn parse_atom(&mut self) -> Result<NodeId, String> {
        match self.next() {
            Some(Tok::Int(n)) => Ok(self.arena.int(n)),
            Some(Tok::LParen) => {
                let e = self.parse_expr()?;
                if !matches!(self.next(), Some(Tok::RParen)) {
                    return Err("Expected closing ')'".to_string());
                }
                Ok(e)
            }
            Some(Tok::Ident(name)) => {
                if matches!(self.peek(), Some(Tok::LParen)) {
                    self.next(); // consume `(`
                    let mut args = Vec::new();
                    if !matches!(self.peek(), Some(Tok::RParen)) {
                        loop {
                            args.push(self.parse_expr()?);
                            if matches!(self.peek(), Some(Tok::Comma)) {
                                self.next();
                            } else {
                                break;
                            }
                        }
                    }
                    if !matches!(self.next(), Some(Tok::RParen)) {
                        return Err(format!("Expected ')' after call to '{}'", name));
                    }
                    self.build_call(&name, args)
                } else {
                    Ok(self.arena.sym(&name))
                }
            }
            other => Err(format!("Unexpected token {:?}", other)),
        }
    }

    fn build_call(&mut self, name: &str, args: Vec<NodeId>) -> Result<NodeId, String> {
        match (name, args.len()) {
            ("sqrt", 1) => Ok(self.arena.sqrt(args[0])),
            ("sin", 1) => Ok(self.arena.raw_op(OpKind::Sin, args)),
            ("cos", 1) => Ok(self.arena.raw_op(OpKind::Cos, args)),
            ("tan", 1) => Ok(self.arena.raw_op(OpKind::Tan, args)),
            ("arcsin" | "asin", 1) => Ok(self.arena.raw_op(OpKind::Arcsin, args)),
            ("arccos" | "acos", 1) => Ok(self.arena.raw_op(OpKind::Arccos, args)),
            ("arctan" | "atan", 1) => Ok(self.arena.raw_op(OpKind::Arctan, args)),
            ("exp", 1) => Ok(self.arena.raw_op(OpKind::Exp, args)),
            ("log" | "ln", 1) => Ok(self.arena.raw_op(OpKind::Log, args)),
            ("conj", 1) => Ok(self.arena.raw_op(OpKind::Conj, args)),
            ("gp", 2) => Ok(self.arena.raw_op(OpKind::Gp, args)),
            ("wedge", 2) => Ok(self.arena.raw_op(OpKind::Wedge, args)),
            ("cyclo", 2) => Ok(self.arena.raw_op(OpKind::Cyclo, args)),
            ("pow", 2) => Ok(self.arena.pow(args[0], args[1])),
            _ => {
                if let Some(op) = self.arena.custom_op_by_name(name) {
                    Ok(self.arena.raw_op(op, args))
                } else {
                    let op = self.arena.register_custom_op(name, &format!("\\operatorname{{{}}}", name), 3.0, false);
                    Ok(self.arena.raw_op(op, args))
                }
            }
        }
    }
}

impl Arena {
    /// Parse an infix expression without quenching (preserving raw AST structure, useful for patterns or unsimplified inputs).
    pub fn parse_raw(&mut self, src: &str) -> Result<NodeId, String> {
        let toks = tokenize(src)?;
        let mut p = Parser {
            arena: self,
            toks,
            pos: 0,
        };
        let node = p.parse_expr()?;
        if p.pos != p.toks.len() {
            return Err(format!("Trailing tokens starting at {:?}", p.peek()));
        }
        Ok(node)
    }

    /// Parse an infix expression and canonically quench it.
    pub fn parse(&mut self, src: &str) -> Result<NodeId, String> {
        let raw = self.parse_raw(src)?;
        Ok(self.quench(raw))
    }

    /// Format a `NodeId` as readable plain-text Sage/Python math syntax.
    pub fn to_plain(&self, id: NodeId) -> String {
        self.fmt_plain(id, 0)
    }

    fn fmt_plain(&self, id: NodeId, prec: u8) -> String {
        match self.get(id) {
            Node::Rat(r) => {
                if r.den == 1 {
                    if r.num < 0 && prec >= 3 {
                        format!("({})", r.num)
                    } else {
                        r.num.to_string()
                    }
                } else if prec >= 2 {
                    format!("({}/{})", r.num, r.den)
                } else {
                    format!("{}/{}", r.num, r.den)
                }
            }
            Node::Sym(sid) => self.sym_name(*sid).to_string(),
            Node::Add(terms) => {
                let mut out = String::new();
                for (i, &t) in terms.iter().enumerate() {
                    let s = self.fmt_plain(t, 1);
                    if i == 0 {
                        out.push_str(&s);
                    } else if let Some(rest) = s.strip_prefix('-') {
                        out.push_str(" - ");
                        out.push_str(rest);
                    } else {
                        out.push_str(" + ");
                        out.push_str(&s);
                    }
                }
                if prec >= 2 {
                    format!("({})", out)
                } else {
                    out
                }
            }
            Node::Mul(factors) => {
                let mut num = Vec::new();
                let mut den = Vec::new();
                let mut neg = false;
                for &f in factors.iter() {
                    if let Node::Rat(r) = *self.get(f) {
                        if r.is_neg_one() {
                            neg = !neg;
                            continue;
                        }
                    }
                    if let Node::Op { op: OpKind::Pow, args } = self.get(f) {
                        if let Node::Rat(re) = *self.get(args[1]) {
                            if re.is_neg_one() {
                                den.push(self.fmt_plain(args[0], 2));
                                continue;
                            } else if re == crate::arena::Rat::NEG_HALF {
                                den.push(format!("sqrt({})", self.fmt_plain(args[0], 0)));
                                continue;
                            }
                        }
                    }
                    num.push(self.fmt_plain(f, 2));
                }
                let nstr = if num.is_empty() {
                    "1".to_string()
                } else {
                    num.join("*")
                };
                let core = if den.is_empty() {
                    nstr
                } else if den.len() == 1 {
                    format!("{}/{}", nstr, den[0])
                } else {
                    format!("{}/({})", nstr, den.join("*"))
                };
                let full = if neg { format!("-{}", core) } else { core };
                if (neg || !den.is_empty() || num.len() > 1) && prec >= 3 {
                    format!("({})", full)
                } else {
                    full
                }
            }
            Node::Op { op: OpKind::Pow, args } => {
                if let Node::Rat(re) = *self.get(args[1]) {
                    if re == crate::arena::Rat::HALF {
                        return format!("sqrt({})", self.fmt_plain(args[0], 0));
                    }
                    if re.is_neg_one() {
                        let s = format!("1/{}", self.fmt_plain(args[0], 2));
                        return if prec >= 2 { format!("({})", s) } else { s };
                    }
                }
                format!("{}^{}", self.fmt_plain(args[0], 3), self.fmt_plain(args[1], 3))
            }
            Node::Op { op, args } => {
                let fname = match op {
                    OpKind::Sin => "sin",
                    OpKind::Cos => "cos",
                    OpKind::Tan => "tan",
                    OpKind::Arcsin => "arcsin",
                    OpKind::Arccos => "arccos",
                    OpKind::Arctan => "arctan",
                    OpKind::Exp => "exp",
                    OpKind::Log => "log",
                    OpKind::Conj => "conj",
                    OpKind::Gp => "gp",
                    OpKind::Wedge => "wedge",
                    OpKind::Cyclo => "cyclo",
                    OpKind::Custom(idx) => &self.custom_op_meta(*idx).name,
                    OpKind::Pow => unreachable!(),
                };
                let inner: Vec<String> = args.iter().map(|&a| self.fmt_plain(a, 0)).collect();
                format!("{}({})", fname, inner.join(", "))
            }
        }
    }
}
