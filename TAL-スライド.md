http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.176.5128&rep=rep1&type=pdf

TAL-0 Abstract Machine

||||||
| ---              | --- | ---: | --- | --- |
| machines         | M | ::= | (H, R, I)               | マシン |
| heaps            | H | ::= | {l1 = I1, ..., ln = In} | ヒープ |
| register file    | R | ::= | {r1 = v1, ..., rk = vk} | レェジスタファイル |
| instr. sequences | I | ::= | jump v \| ι; I          | インストラクションシーケンス |
| registers        | r | ::= | r1 \| r2 \| ... \| rk   | レジスタ |
| integers         | n |     |               | 整数 |
| labels           | l |     |               | ラベル |
| operands         | v | ::= | r \| n \| l   | オペランド |
| instructions     | ι | ::= | rd := v       | (move) インストラクション (ムーブ) |
|                  |   |  \| | rd := rs + v  | (add,addi) (足し算) |
|                  |   |  \| | ifeq r jump v | (beq) (ブランチ) |


```
| machines         | M | ::= | (H, R, I)               | マシン |
| heaps            | H | ::= | {l1 = I1, ..., ln = In} | ヒープ |
| register file    | R | ::= | {r1 = v1, ..., rk = vk} | レェジスタファイル |
| instr. sequences | I | ::= | jump v \| ι; I          | インストラクションシーケンス |
| registers        | r | ::= | r1 \| r2 \| ... \| rk   | レジスタ |
| integers         | n |     |               | 整数 |
| labels           | l |     |               | ラベル |
| operands         | v | ::= | r \| n \| l   | オペランド |
| instructions     | ι | ::= | rd := v       | (move) インストラクション (ムーブ) |
|                  |   |  \| | rd := rs + v  | (add,addi) (足し算) |
|                  |   |  \| | ifeq r jump v | (beq) (ブランチ) |
```
