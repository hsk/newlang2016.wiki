TAL

## SYSTEM F λF　多相ラムダ計算

```
types
τ, σ ::= α 型変数
       | int 整数
       | τ1 → τ2 関数
       | ∀α.τ 多相関数型
       | <~τ> タプル
annotated terms
e ::= uτ
terms
u ::= x 変数
    | i 整数
    | fix x(x1:τ1):τ2.e
    | e1 e2 関数適用
    | Λα.e
    | e[τ]
    | <~e>
    | πi(e)
    | e1 p e2
    | if0(e1, e2, e3)
primitives
p ::= +
    | −
    | ×
type contexts
∆ ::= α1,...,αn
value contexts
Γ ::= x1:τ1,...,xn:τn
```

型付け規則 Static Semantics of λF

```
(FTV(τ) ⊆ ∆)
------------　【型】
∆ |-F τ

∆;Γ |-F u : τ
-----------------　【アノテーション付き項】
∆;Γ |-F uτ : τ

(Γ(x) = τ)
-----------------　【変数】
∆;Γ |-F x : τ

-----------------　【整数】
∆;Γ |-F i : int


∆ |-F τ1   ∆ |-F τ2
∆;Γ,x:τ1→τ2,x1:τ1 |-F e : τ2   (x,x1 ∉ Γ)
------------------------------------------ 【fix】
∆;Γ |-F fix x(x1:τ1):τ2.e : τ1 → τ2

∆;Γ |-F e1 : τ1 → τ2   ∆;Γ |-F e2 : τ1
---------------------------------------- 【関数適用】
∆;Γ |-F e1 e2 : τ2

∆,α; Γ |-F e : τ
------------------------------ (α ∉ ∆)　【】
∆; Γ |-F Λα.e : ∀α.τ

∆ |-F τ   ∆;Γ |-F e : ∀α.τ'
---------------------------　【】
∆;Γ |-F e[τ] : τ'[τ/α]

∆;Γ |-F ei : τi
---------------------------------　【タプル】
∆;Γ |-F <e1,...,en> : <τ1,...,τn>

∆;Γ |-F e : <τ1,...,τn>
----------------------- (1 ≤ i ≤ n)　【】
∆;Γ |-F πi(e) : τi

∆;Γ |-F e1 : int   ∆;Γ |-F e2 : int
-----------------------------------　【２項演算子】
∆;Γ |-F e1 p e2 : int

∆;Γ |-F e1 : int   ∆;Γ |-F e2 : τ   ∆;Γ |-F e3 : τ
-------------------------------------------------- 【if式】
∆;Γ |-F if0(e1, e2, e3) : τ
```

## λK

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

## λF to λK 変換

```
K[[α]]           def= α
K[[int]]         def= int
K[[τ1 → τ2]]     def= (K[[τ1]], Kcont[[τ2]]) → void
K[[∀α.τ ]]       def= ∀[α].(Kcont[[τ ]]) → void
K[[<τ1,...,τn>]] def= <K[[τ1]],..., K[[τn]]>
Kcont[[τ]]       def= (K[[τ ]]) → void
Kprog[[uτ]]      def= Kexp[[uτ]](λx:K[[τ]].halt[K[[τ]]]xK[[τ]])Kcont[[τ]]
Kexp[[yτ]]k      def= k(yK[[τ]])
Kexp[[iτ]]k      def= k(iK[[τ]])
Kexp[[(fix x(x1:τ1):τ2.e)τ]]k def= k((fix x(x1:K[[τ1]], c:Kcont[[τ2]]).Kexp[[e]]cKcont[[τ2]])K[[τ]])
Kexp[[(u1τ1 u2τ2)τ]]k def= Kexp[[u1τ1]](λx1:K[[τ1]].
                             Kexp[[u2τ2]](λx2:K[[τ2]].
                               x1K[[τ1]] (x2K[[τ2]], k))Kcont[[τ2]])Kcont[[τ1]]
Kexp[[(Λα.uτ )τ']]k def= k((λ[α](c:Kcont[[τ]]).Kexp[[uτ]]cKcont[[τ]])K[[τ']])
Kexp[[(uτ [σ])τ']]k def= Kexp[[uτ]](λx:K[[τ]].xK[[τ]][K[[σ]]](k))Kcont[[τ]]
Kexp[[<u1τ1,...,unτn>τ]]k def= Kexp[[u1τ1]](λx1:K[[τ1]]. ···
                                 Kexp[[unτn]](λxn:K[[τn]].
                                   k(<x1K[[τ1]],...,xnK[[τn]]> K[[τ]]))Kcont[[τn]] ···)Kcont[[τ1]]
Kexp[[πi(uτ)τ']]k   def= Kexp[[uτ]](λx:K[[τ]]. let y = πi(x) in k(yK[[τ']]))Kcont[[τ]]
Kexp[[e1 p e2τ ]]k  def= Kexp[[e1]](λx1:int.
                           Kexp[[e2]](λx2:int.
                             let y = x1 p x2 in k(yint))Kcont[[int]])Kcont[[int]]
Kexp[[if0(e1, e2, e3)τ]]k def= Kexp[[e1]](λx:int.
                                 if0(xint, Kexp[[e2]]k, Kexp[[e3]]k))Kcont[[int]]
```

## SIMPLIFIED POLYMORPHIC CLOSURE CONVERSION　λC

Changes from λK to λC.

Additional syntactic constructs:

```
types τ,σ ::= ... | ∃α.τ
values u ::= ... | v[τ ] | pack [τ1, v] as τ2
declarations d ::= ... | [α, x] = unpack v
terms e ::= ... | replace v[~τ](~v) by v(~v)
```

The typing rule for fix x[α~](x1:τ1,...,xn:τn).e is replaced by:

```
α~ `C τi α~; x:∀[α~](τ1,...,τn) → void, x1:τ1,...,xn:τn `C e
∆; Γ `C fix x[α~](xn:τ1,...,xn:τn).e : ∀[α~](τ1,...,τn) → void
```

The typing rule for v[~τ ](~v) is replaced by:

```
∆; Γ `C v : (τ1,...,τn) → void ∆; Γ `C vi : τi
∆; Γ `C v(v1,...,vn)
```

Additional typing rules:

```
∆ `C σ ∆; Γ `C v : ∀[α, β~].(~τ) → void
∆; Γ `C v[σ]:(∀[β~].(~τ[σ/α]) → void)
∆ `C τ1 ∆; Γ `C v : τ2[τ1/α]
∆; Γ `C pack [τ1, v] as ∃α.τ2 : ∃α.τ2
∆; Γ `C v : ∃α.τ (∆, α); (Γ, x:τ ) `C e
∆; Γ `C let [α, x] = unpack v in e (α /∈ ∆ ∧ x /∈ Γ)
```

Shorthand:

```
v[ ]                      def= v
u∀[α,β~].(~σ)→void [τ,~τ] def= (u∀[α,β~].(~σ)→void [τ ])∀[β~].(~σ[τ/α])→void [~τ ]
```
