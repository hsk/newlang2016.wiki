TALを調べる

λK 構文

```
types 型
τ, σ ::= α
       | int
       | ∀[α~].(~τ) → void
       | hτ1,...,τni
annotated values アノテーション付き値
v ::= uτ
values 値
u ::= x
    | i
    | fix x[α~](x1:τ1,...,xn:τn).e
    | h~vi
primitives プリミティブ
p ::= +
    | −
    | ×
declarations 宣言
d ::= x = v
    | x = πi v
    | x = v1 p v2
terms 項
e ::= let d in e
    | v[~τ ](~v)
    | if0(v, e1, e2)
    | halt[τ ]v
type contexts 型文脈
∆ ::= α1,...,αn
value contexts 値文脈
Γ ::= x1:τ1,...,xn:τn
```
