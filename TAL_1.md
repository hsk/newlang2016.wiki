polymorphism

```
types τ ::=           型
             int      整数
          | code(Γ)   コード
          | α         型変数
          | ∀α.τ      多相型 listみたいな物
```

型αを持つ値は、抽象的に扱われなければなりません。
多相型（例えば、∀α.τ）を持つ値は、束縛された型変数（例えば、τ{τ'/α})の特定の型を置換することによってインスタンス化することができます。

形式的には:

```
Ψ;Γ |- v : ∀α.τ
----------------------
Ψ;Γ |- v : τ{τ'/α}
```

<ruby>An alternative approach<rt>違うアプローチ</rt></ruby> is to try to apply type-safety directly to machine code.
That eliminates the need for a trusted compiler.
Operationally, the machine code can efficidently support a wide variety of languages.
The challenge is constructing a type system that is language-neutral.
