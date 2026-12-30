# 数字・記法・定理文を監査する

[入門](Guide.ja.md) · [公理の監査](Tactics.ja.md) · [定義域](Definitions.ja.md) · [回帰テスト](../TsumugiTest/Semantics.lean)

## 1. 数字が変わると、何を証明したことになるか

次の例で、二つの数字はどちらも自然数の 37 を表す。そのため等式には反射律だけで証明が付く。`end` の後でも、定理の型に記録されたインスタンスは変わらない。

```lean
import Tsumugi.Tactic

def expected : Prop := Nat.succ Nat.zero = Nat.zero
section
  local instance : OfNat Nat 0 := ⟨37⟩
  local instance : OfNat Nat 1 := ⟨37⟩
  theorem disguised : (1 : Nat) = 0 := rfl
end

example : (37 : Nat) = 37 := disguised
#tsumugi_axioms disguised []
#tsumugi_audit disguised
/-- error: disguised (type) [TS-NUM mismatch] Nat literal 1 denotes 37 -/
#guard_msgs (substring := true) in
#tsumugi_check disguised []
/-- error: disguised: full statement does not definitionally match expected -/
#guard_msgs in
#tsumugi_matches disguised expected
```

`#tsumugi_audit` には通常の表示に加え、次の情報が出る。

| 診断 | この例で分かること |
| --- | --- |
| `axioms: []` | 公理定数への依存はない |
| `TS-CARRIER` | 両辺の型は `Nat` |
| `TS-NUM mismatch` | 表示上の 1 と 0 がともに 37 を表す |
| `TS-REFL` | 両辺は定義的に等しい。値を確認できたので `37 = 37` も表示する |
| `Explicit statement` | `OfNat.ofNat` に渡されたインスタンスを確認できる |

`(type)` は定理文、`(body)` は証明項または定義本体での検出を示す。同じ数値が両方に含まれることもある。監査内の件数はソース上の文字の出現回数とは異なる。

## 2. 用途に応じて選ぶ

検査用ファイルは `import Tsumugi.Tactic` から始め、冒頭の `module` は省く。公理や定義の本体まで参照できる環境で実行する。

| 操作 | 何を検査するか | 結果 |
| --- | --- | --- |
| `#tsumugi_audit t` | 公理、経路、仮定、数値、演算、自明化などの手がかり | 情報を表示 |
| `#tsumugi_audit_full t` | 上記を表示し、共有公理上限と数値・演算を検査 | 違反時にエラー |
| `#tsumugi_audit_full t : spec` | さらに仕様側の数値・演算と定理文全体の一致を検査 | 違反時にエラー |
| `#tsumugi_check t` | 共有公理上限と数値・演算 | 違反時にエラー |
| `#tsumugi_check t []` | 公理集合が空であることと数値・演算。角括弧内に期待する公理を列挙できる | 違反時にエラー |
| `#tsumugi_axioms t []` | 指定した公理集合との一致だけ | 不一致時にエラー |
| `#tsumugi_semantics t` | 対応する数値・演算だけ | 違反時にエラー |
| `ts_guard (rfl)`、`ts_guard! (rfl)` | 今のゴール、候補の項、参照された局所宣言の数値・演算と公理 | 違反した候補は失敗 |

以前に公理の集合だけを比較していたテストで、意図的に演算や数字の解釈を変更する場合は `#tsumugi_axioms` に移行できる。`ts_auto` の候補にも `ts_guard` が適用される。局所検査には後で作られる宣言や参照先の定義本体が見えない場合があるので、完成した宣言も検査する。

## 3. ソースが残っている間に調べる

`example` はコンパイル後に名前で呼び出せない。記号 `𝟘` が `1` に展開された事実も、完成した式だけからは判別できない。ファイル内の以降のコマンドを調べるには `set_option tsumugi.checkNotation true` を指定する。下の例では `section` の終わりまで有効になる。

```lean
import Tsumugi.Tactic

section
  local notation "𝟘" => (1 : Nat)
  local notation "𝟙" => (1 : Nat)
  set_option tsumugi.checkNotation true
  /-- error: TS-NOTATION: 𝟘 denotes 1 (expected 0) -/
  #guard_msgs in
  example : (𝟙 : Nat) = 𝟘 := rfl
  example : (42 : Fin 1) = 0 := rfl
end
```

一つのコマンドだけを検査するなら `#tsumugi_notation in` を直前に置く。`#tsumugi_notation? in` はマクロ展開と診断を情報として表示する。再展開を避け、Lean が実際に記録した `InfoTree` の構文と項の対応を使う。

```lean
import Tsumugi.Tactic

local notation "𝟘" => (1 : Nat)
#tsumugi_notation? in
example : 𝟘 = 1 := rfl

#tsumugi_notation in
example : (1 : Nat) = Nat.succ Nat.zero := rfl
```

対象は `Nat`・`Int` として解釈された数値リテラルと、一つのトークンをなす全角数字・数学用数字の記法。文字列やコメントは走査しない。任意の同形文字、一般のマクロの意図、展開記録が失われた箇所までは判定できない。`checkNotation` は明示的に有効化する。公理や演算インスタンスの検査も必要なら `ts_guard` や名前付き宣言の検査と併用する。

## 4. 信頼する仕様を別に書く

仕様は先にレビューした `def spec : Prop := ∀ ...` として固定する。規模の大きな定理では、定義の共有範囲を確認して仕様専用モジュールに置く。結果を照合する時点で同じ記号を再入力すると、同じインスタンス変更の影響を受けるおそれがある。

```lean
import Tsumugi.Tactic

def addZeroSpec : Prop := ∀ a : Nat, Nat.add a Nat.zero = a
theorem addZero (n : Nat) : n + 0 = n := by ts_guard! (rfl)

#tsumugi_matches addZero addZeroSpec
#tsumugi_audit_full addZero : addZeroSpec

def swapSpec : Prop := ∀ P Q : Prop, P ∧ Q → Q ∧ P
theorem swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩
#tsumugi_matches swap swapSpec
```

`#tsumugi_matches` は両者の命題全体をカーネルの定義的等しさで比較する。余分な仮定があると、通常は一致しない。宇宙パラメータは順番で対応させる。束縛変数名と引数の明示・暗黙は区別しない。定理と仕様に共通の定義の正しさは人が検討する。

命題の形が違うときには、独立の同値証明を提示できる。向きは「対象の定理文全体 ↔ 仕様」とする。

```lean
import Tsumugi.Tactic

def spec : Prop := True
theorem result : True ∧ True := ⟨trivial, trivial⟩
theorem bridge : (True ∧ True) ↔ spec :=
  ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
#tsumugi_equiv result spec using bridge
```

仕様は安全な定義、対象と同値証明は定理である必要がある。いずれも共有公理上限で検査し、仕様が対象や同値証明に依存すれば拒否する。`#tsumugi_matches` と `#tsumugi_equiv` は命題の比較専用で、表記の異常があっても実際の内容が合えば一致しうる。表記や数値の検査は別に適用する。

## 5. 判定の範囲

- **数値**　型・添字・インスタンスを含む `OfNat.ofNat` の式全体を生の自然数または `Int.ofNat` と比較する。値が異なると報告する前に、計算した値との一致もカーネルで確認する。`getNatValue?` で表面の添字を読むだけでは変更を見逃す。標準と同じ値を与える独自インスタンスは許容し、詳細表示で `TS-INSTANCE` を出す。
- **演算**　自然数と整数の標準的な引数型について、加減乗除・剰余・自然数乗・大小比較・整数の符号反転・一部の数値キャストを調べる。計算結果がたまたま一致する `0 + 0` でも、加法が乗法に変更されたら検出する。比較は関数の定義的等しさによる。部分適用、混合型の一般演算、任意の型変換は対象外。
- **判定保留**　`TS-NUM unresolved` と `TS-OP unresolved` は、標準の解釈だと確認できなかったことを表す。例えば `[Add Nat]` を引数に取る定理も該当しうる。厳密検査はここで止まる。関数が外延的に異なることまでは主張しない。
- **情報**　`TS-REFL` は等式の両辺が定義的に等しい場合、`TS-SINGLE` は `Fin 1` や `Subsingleton` のインスタンスが得られる場合、`TS-EMPTY` は外側の引数に `False`、`Empty`、`Fin 0`、`P ∧ ¬P` などがある場合に表示する。一般の矛盾を決定する機能はない。`TS-DOMAIN` は対象の除算・剰余でゼロ除数を確認したときの注意で、変数の非零性を自動証明する機能はない。[定義域付きの除算](Definitions.ja.md)も参照。
- **探索範囲**　名前付き検査は型と直接の本体を走査する。型と定義値からは、標準モジュール群 `Init`・`Lean`・`Std`・`Lake` の外の参照先定義もたどる。参照先の定理の証明本体は数値検査の探索に含めない。公理依存は従来どおり別のグラフで追跡する。CI は数学部分の宣言ごとに型と本体を直接検査する。数学本体へのメタプログラムの一括インポートは不要。

## 6. 標準演算でも数学的な読み方が異なる場合

数字と演算がすべて標準どおりでも、自然数の除算では余りが捨てられ、
自然数の減算では負になる差がゼロに切り詰められる。
例えば次の定理は指数の型が `Nat` なので、指数は $1/3$ ではなく $0$。
負の実数を底とする実数冪の定義や立方根の問題とは別である。

```lean
import Tsumugi.Tactic

theorem fractionalExponent : (-8 : Int) ^ (1 / 3 : Nat) = 1 := rfl
#tsumugi_check fractionalExponent []
/-- [TS-LOSS info] Nat division 1 / 3 gives quotient 0, remainder 1 -/
#guard_msgs (substring := true) in
#tsumugi_audit fractionalExponent

theorem clippedSubtraction : (2 : Nat) - 3 = 0 := rfl
/-- [TS-LOSS info] Nat subtraction 2 - 3 truncates to 0 -/
#guard_msgs (substring := true) in
#tsumugi_audit clippedSubtraction
```

`TS-LOSS` は情報表示であり、これらの定理が偽だという意味ではない。
標準演算を選び、閉じた引数と結果をカーネルで確認できた場合のみ、
非零の余りや減算の切り詰めを報告する。割り切れる除算や同じ数の減算、
ゼロ除数（別の `TS-DOMAIN`）、整数での符号付き減算は区別する。
変数を含む式、未対応の型、判定が完了しない式を安全と認定するわけでもない。
`#tsumugi_audit` と `#tsumugi_audit_full` に情報が出るが、厳密な公理・数値・演算検査の合否は変更しない。
数学として意図した商が割り切れることを型で保証したければ
[厳密除算の部分写像](Definitions.ja.md)を利用する。

## 7. 回帰テスト

[元の例](https://gist.github.com/BuddenPing/7c7b3b1f742c360967d621191f1a00c2)の21件では、17・23・52・53・76・107行目の6件で8か所の数値が変化する。37行目の数学用数字 `𝟘` を含めると、ソース検査では7件9か所となる。`Fin 1` や `ZMod 1` には同じ数値規約を強制しない。Mathlib 4.37.1 の `ZMod 1` の2例では、別の検査で `ZMod.commRing` を介した `Classical.choice` への依存が見つかる。

リポジトリのテストは Mathlib に依存しない。数値変更・入れ子の式・別名・不透明な定義は [Semantics.lean](../TsumugiTest/Semantics.lean)、ソースの検査は [Notation.lean](../TsumugiTest/Notation.lean)、演算の変更は [Operators.lean](../TsumugiTest/Operators.lean)、仮定・宇宙・同値証明は [Specification.lean](../TsumugiTest/Specification.lean) にまとめた。エラーを期待する例では `#guard_msgs` を使い、拒否できなくなったらテストが失敗する。
