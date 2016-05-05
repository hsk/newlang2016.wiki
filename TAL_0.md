TAL-0 Abstract Machine

## 構文 BNF

```
machines         M ::= (H, R, I)               マシン
heaps            H ::= {l1 = I1, ..., ln = In} ヒープ
register file    R ::= {r1 = v1, ..., rk = vk} レジスタファイル
instr. sequences I ::= jump v | ι; I           インストラクションシーケンス
registers        r ::= r1 | r2 | ... | rk      レジスタ
integers         n                             整数
labels           l                             ラベル
operands         v ::= r | n | l               オペランド
instructions     ι ::=                         インストラクション
                       rd := v       (move)    ムーブ
                     | rd := rs + v  (add,addi)足し算
                     | ifeq r jump v (beq)     ブランチ
```

## プログラム例

```
M=({
  prod =
    r3 := 0; // res := 0
    jump loop,
  loop =
    if r1 jump done; // if a = 0 goto done
    r3 := r2 + r3; // res := res + b
    r1 := r1 + -1; // a := a - 1
    jump loop,
  done =
    jump r4 // return
},{r1=1,r2=1,r3=0},{jump prod})
```

## 評価規則 (Small-Step)

```
H(Rˆ(v)) = I
---------------------------- (E-Jump)
(H, R, jump v) −-> (H, R, I)

-------------------------------------------- (E-Move)
(H, R, rd := v; I) −-> (H, R[rd = Rˆ(v)], I)

R(rs) = n1   Rˆ(v) = n2
--------------------------------------------------- (E-Add)
(H, R, rd := rs + v; I) −-> (H, R[rd = n1 + n2], I)

R(r) = 0   H(Rˆ(v)) = I'
--------------------------------------- (E-IfTrue)
(H, R, ifeq r jump v; I) −-> (H, R, I')

R(r) = n   n != 0
--------------------------------------- (E-IfFalse)
(H, R, ifeq r jump v; I) −-> (H, R, I)
```

## 参考文献

[1] http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.176.5128&rep=rep1&type=pdf
