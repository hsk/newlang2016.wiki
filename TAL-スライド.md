http://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.176.5128&rep=rep1&type=pdf

TAL-0 Abstract Machine

| | | | | |
| ---              | --- | ---: | --- | --- |
| machines         | M | ::= | (H, R, I)               | |
| heaps            | H | ::= | {l1 = I1, ..., ln = In} | |
| register file    | R | ::= | {r1 = v1, ..., rk = vk} | |
| instr. sequences | I | ::= | jump v \| ι; I | |
| registers        | r | ::= | r1 \| r2 \| . . . \| rk | |
| integers         | n | | | |
| labels           | l | | | |
| operands         | v | ::=| r \| n \| l | |
| instructions     | ι | ::=| rd := v       | (move) |
|                  |   | \| | rd := rs + v  | (add,addi) |
|                  |   | \| | ifeq r jump v | (beq)  |


<table border="0">
  <tr><td>aa<td>bb<td>cc
  <tr><td>aa<td>bb<td>cc
  <tr><td>aa<td>bb<td>cc
</table>