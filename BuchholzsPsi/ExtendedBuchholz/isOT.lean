import BuchholzsPsi.ExtendedBuchholz.isNF

/-! `isOT`・`isSubOT` の定義と `isSubOT s ↔ isNF s`。 -/

open T

def Lim : Nat → T
| 0 => Z
| n + 1 => P (Lim n) Z Z

inductive isOT : T → Prop where
| base (n : Nat) : isOT (P Z (Lim n) Z)
| step (s t : T) (h : isOT s) : isOT (fund s t)

inductive isSubT (s : T) : T → Prop where
| refl : isSubT s s
| sub {a b c : T} : isSubT s a → isSubT s (P a b c)
| arg {a b c : T} : isSubT s b → isSubT s (P a b c)
| tail {a b c : T} : isSubT s c → isSubT s (P a b c)

def isSubOT (s : T) : Prop := ∃ y : T, isOT y ∧ isSubT s y

namespace T

theorem isNF_Lim : ∀ n, isNF (Lim n) ∧ B Z (· < Lim n) (Lim n)
| 0 => ⟨trivial, trivial⟩
| n + 1 =>
  have ⟨h, h'⟩ := isNF_Lim n
  ⟨⟨h, trivial, trivial, trivial, trivial⟩, trivial, fun _ =>
    ⟨trivial, B_mono (fun _ h => trans h (s0_lt ..)) h', trivial⟩⟩

theorem isNF_of_isOT {s : T} (h : isOT s) : isNF s ∧ lv s = Z := by
  induction h with
  | base n => exact ⟨⟨trivial, (isNF_Lim n).1, trivial, (isNF_Lim n).2, trivial⟩, rfl⟩
  | step s t _ ih => exact (fund_spec ih.1 ih.2 t).1

theorem isOT_of_le {x : T} (hx : isNF x) (s : {t : T // isNF t}) :
    isOT s.1 → x ≤ s.1 → isOT x := by
  induction s using wf_NF.induction with
  | _ s ih =>
    rintro hs (h | rfl)
    · have ⟨t, h1, h2⟩ := (fund_spec s.2 (isNF_of_isOT hs).2 Z).2 x hx h
      have hs := isOT.step _ t hs
      exact ih ⟨_, (isNF_of_isOT hs).1⟩ h2 hs h1
    · exact hs

theorem exists_bound : ∀ x : T, ∃ n, ∀ m, n ≤ m → x < Lim m ∧ B Z (· < Lim m) x
| Z => ⟨1, fun | _ + 1, _ => ⟨trivial, trivial⟩⟩
| P a b c => by
  have ⟨n1, h1⟩ := exists_bound a
  have ⟨n2, h2⟩ := exists_bound b
  have ⟨n3, h3⟩ := exists_bound c
  exact ⟨n1 + n2 + n3 + 1, fun | m + 1, hm => ⟨.inl (h1 m (by omega)).1, (h3 _ (by omega)).2,
    fun _ => ⟨(h2 _ (by omega)).1, (h1 _ (by omega)).2, (h2 _ (by omega)).2⟩⟩⟩

theorem isNF_of_isSubT {s y : T} (h : isSubT s y) : isNF y → isNF s := by
  induction h <;> simp_all [isNF]

theorem _root_.isSubOT_iff_isNF (s : T) : isSubOT s ↔ isNF s := by
  refine ⟨fun ⟨_, hy, h⟩ => isNF_of_isSubT h (isNF_of_isOT hy).1, fun h => ?_⟩
  have ⟨n, hn⟩ := exists_bound s
  have ⟨h1, h2⟩ := hn n (Nat.le_refl n)
  have hw {t} : t ≤ Lim n → t < P (Lim n) s Z := (le_lt · (s0_lt ..))
  have hs := isOT.base (n + 2)
  refine ⟨P Z (P (Lim n) s Z) Z, isOT_of_le ⟨trivial, ⟨(isNF_Lim n).1, h, trivial, B_of_lt h h1,
    trivial⟩, trivial, ⟨trivial, fun _ => ⟨hw (.inl h1), ?_⟩⟩, trivial⟩ ⟨_, (isNF_of_isOT hs).1⟩
    hs (.inl (lt_P1 (.inl (s0_lt ..)))), .arg (.arg .refl)⟩
  exact ⟨B_mono (fun _ h => hw (.inl h)) (isNF_Lim n).2, B_mono (fun _ h => hw (.inl h)) h2⟩

end T
