# Virtual Machine

レジスタマシンとして作る。
テキストのシンタックスがある。
OCamlでパーサを作る。
操作的意味論がある。
プリミティブはintとcharにする。
関数がある。
キャスト命令がある。

## 構文

### 型

    t ::=
        | i32 32ビット整数
        | t (t)* 関数

基本的にLLVMのシンタックスのサブセットとして作成する。
カリー化された関数は関数ポインタを返す関数として実装する。

## オペレータ

    r ::= %id ラベル名
        | %r レジスタ名
    op ::= n 整数
         | r ローカル参照
         | @g グローバル名
    ops ::= op | op ops

## インストラクション

    %r = add t op, op
    %r = sub t op, op
    %r = call t op()
    ; %r = bitcast t op to t
    %r = icmp sle t op, op
    br i1 op, label id1, label id2
    id1:
      ret t op
    id2:
      ret t op

### 関数

    define t @g() {
      ops
    }

## 関数定義

    define i32 @main() {
      %1 = call i32 @a()
      ret i32 %1
    }

    define i32 @a() {
      ret i32 2
    }
## VMの機能

変数は書き換え不可。
mallocしたデータはリファレンス。リファレンスは中味を書き換え可能。
構造体は書き換え不能だけど、フィールドがリファレンスなら書き換え可能。
構造体自体もリファレンスとして扱われる。
配列も内部は書き換え可能なのでリファレンス。

## C言語出力

## GC

boehm-gcを使ってGCをする。

## 参考文献

http://www.nimblemachines.com/zinc-abstract-machine/
