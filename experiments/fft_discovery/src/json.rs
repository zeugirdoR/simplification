//! Minimal zero-dependency JSON builder for `results.json`.

pub struct JsonVal(pub String);

impl JsonVal {
    pub fn str(s: &str) -> Self {
        let mut out = String::with_capacity(s.len() + 2);
        out.push('"');
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c => out.push(c),
            }
        }
        out.push('"');
        JsonVal(out)
    }

    #[allow(dead_code)]
    pub fn bool(v: bool) -> Self {
        JsonVal(if v { "true".to_string() } else { "false".to_string() })
    }

    pub fn usize(v: usize) -> Self {
        JsonVal(v.to_string())
    }

    pub fn int(v: i64) -> Self {
        JsonVal(v.to_string())
    }

    pub fn float(v: f64) -> Self {
        JsonVal(format!("{:.6}", v))
    }

    pub fn arr(items: Vec<JsonVal>) -> Self {
        let inner: Vec<String> = items.into_iter().map(|x| x.0).collect();
        JsonVal(format!("[{}]", inner.join(", ")))
    }

    pub fn obj(fields: Vec<(&str, JsonVal)>) -> Self {
        let parts: Vec<String> = fields
            .into_iter()
            .map(|(k, v)| format!("{}: {}", JsonVal::str(k).0, v.0))
            .collect();
        JsonVal(format!("{{{}}}", parts.join(", ")))
    }

    pub fn obj_pretty(fields: Vec<(&str, JsonVal)>, indent: usize) -> Self {
        let pad = " ".repeat(indent);
        let inner_pad = " ".repeat(indent + 2);
        let parts: Vec<String> = fields
            .into_iter()
            .map(|(k, v)| format!("{}{}: {}", inner_pad, JsonVal::str(k).0, v.0))
            .collect();
        JsonVal(format!("{{\n{}\n{}}}", parts.join(",\n"), pad))
    }

    pub fn arr_pretty(items: Vec<JsonVal>, indent: usize) -> Self {
        let pad = " ".repeat(indent);
        let inner_pad = " ".repeat(indent + 2);
        let parts: Vec<String> = items
            .into_iter()
            .map(|v| format!("{}{}", inner_pad, v.0))
            .collect();
        JsonVal(format!("[\n{}\n{}]", parts.join(",\n"), pad))
    }
}
