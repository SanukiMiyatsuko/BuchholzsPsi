import BuchholzsPsi.Buchholz.isNF

/-! `isOT`・`isSubOT` の定義と、`isOT a ↔ isNF a ∧ a < P 1 Z Z`、`isSubOT s ↔ isNF s`。 -/

namespace Buchholz

open T

section OT

inductive isOT : T → Prop where
| base (n : Nat) : isOT (P 0 (P n Z Z) Z)
| step (s t : T) (h : isOT s) : isOT (fund s t)

inductive isSubT (s : T) : T → Prop where
| refl : isSubT s s
| arg {a : Nat} {b c : T} : isSubT s b → isSubT s (P a b c)
| tail {a : Nat} {b c : T} : isSubT s c → isSubT s (P a b c)

def isSubOT (s : T) : Prop := ∃ y : T, isOT y ∧ isSubT s y

theorem not_lt_one {n : Nat} {a b : T} : ¬ P (n + 1) a b < P 1 Z Z
| .inl h => absurd h (Nat.not_lt.mpr (Nat.le_add_left ..))
| .inr ⟨_, h⟩ => h.elim (not_lt_Z _) (not_lt_Z _ ·.2)

theorem dom_ne_Om {m : Nat} : ∀ {a : T}, isNF a → a < P 1 Z Z → dom a ≠ .Om m
| Z, _, _ => nofun
| P 0 s1 Z, _, _ => by cases hd : dom s1 <;> simp [dom, hd]
| P 0 _ (P t0 t1 t2), h, h' => @dom_ne_Om m (P t0 t1 t2) h.2.1 (T_lt_trans h.2.2.2 h')
| P (_ + 1) _ _, _, h => (not_lt_one h).elim

theorem isNF_P {n : Nat} {s : T} (hs : isNF s) (h : ∀ x, x = s ∨ G 0 x s → x < P n Z s) :
    isNF (P 0 (P n Z s) Z) := by
  refine ⟨⟨trivial, hs, nofun, h s (.inl rfl)⟩, trivial, ?_, trivial⟩
  rintro x (⟨_, rfl | hx⟩ | hx)
  · trivial
  · exact hx.elim
  · exact h x (.inr hx)

theorem isNF_of_isOT {a : T} (h : isOT a) : isNF a ∧ a < P 1 Z Z := by
  induction h with
  | base n => exact ⟨isNF_P trivial fun | _, .inl rfl => trivial, .inl Nat.one_pos⟩
  | step s t _ ih =>
    have hd m : dom s ≠ .Om m := dom_ne_Om ih.1 ih.2
    refine ⟨isNF_fund ih.1 fun m h => (hd m h).elim, ?_⟩
    by_cases hs : s = Z
    · rw [hs]; trivial
    · exact T_lt_trans (fundStep_lt ⟨hs, t, fun m h => (hd m h).elim, rfl⟩) ih.2

theorem isOT_of_transGen {a b : T} (h : Relation.TransGen fundStep b a) : isOT a → isOT b := by
  induction h with
  | single h => obtain ⟨_, t, _, rfl⟩ := h; exact .step _ t
  | tail _ h ih => obtain ⟨_, t, _, rfl⟩ := h; exact ih ∘ .step _ t

theorem isOT_iff {a : T} : isOT a ↔ isNF a ∧ a < P 1 Z Z := by
  refine ⟨isNF_of_isOT, fun ⟨h, h1⟩ => ?_⟩
  have ⟨n, hn⟩ : ∃ n, a < P 0 (P n Z Z) Z := match a, h1 with
    | Z, _ => ⟨0, trivial⟩
    | P 0 Z _, _ => ⟨0, lt_P1 trivial⟩
    | P 0 (P n _ _) _, _ => ⟨n + 1, lt_P1 (.inl (Nat.lt_succ_self n))⟩
    | P (_ + 1) _ _, h1 => (not_lt_one h1).elim
  exact isOT_of_transGen ((lt_iff_transGen h).mp hn) (.base n)

theorem isNF_of_isSubT {s : T} : ∀ {y : T}, isSubT s y → isNF y → isNF s
| _, .refl, hy => hy
| _, .arg h, hy => isNF_of_isSubT h hy.1
| _, .tail h, hy => isNF_of_isSubT h hy.2.1

theorem exists_bound : ∀ s : T, ∃ n, ∀ m, n ≤ m → ∀ x c, x = s ∨ G 0 x s → x < P m Z c
| Z => ⟨0, fun | _, _, _, _, .inl rfl => trivial⟩
| P s0 s1 s2 => by
  have ⟨n1, h1⟩ := exists_bound s1
  have ⟨n2, h2⟩ := exists_bound s2
  refine ⟨s0 + 1 + n1 + n2, fun m hm x c => ?_⟩
  rintro (rfl | ⟨_, h⟩ | h)
  · exact .inl (by omega)
  · exact h1 m (by omega) x c h
  · exact h2 m (by omega) x c (.inr h)

theorem isSubOT_iff_isNF {s : T} : isSubOT s ↔ isNF s := by
  constructor
  · exact fun ⟨_, hy, h⟩ => isNF_of_isSubT h (isNF_of_isOT hy).1
  · intro h
    have ⟨n, hn⟩ := exists_bound s
    have hy := isNF_P h fun x => hn n (Nat.le_refl n) x s
    exact ⟨_, isOT_iff.mpr ⟨hy, .inl Nat.one_pos⟩, .arg (.tail .refl)⟩

end OT

#print axioms isOT_iff
#print axioms isSubOT_iff_isNF

end Buchholz
