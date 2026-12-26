import BuchholzsPsi.ExtendedBuchholz.isNF

/-! `isOT`・`isSubOT` の定義と、`isOT a ↔ isNF a ∧ a < P (P Z Z Z) Z Z`、`isSubOT s ↔ isNF s`。 -/

namespace ExtendedBuchholz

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

theorem dom_ne_Om {m : T} : ∀ {a : T}, isNF a → a < P (P Z Z Z) Z Z → dom a ≠ .Om m
| Z, _, _ => nofun
| P Z s1 Z, _, _ => by
  simp only [dom, df]
  obtain ⟨_ | _ | _ | l, f⟩ := df s1 <;> simp [not_lt_Z]
| P Z _ (P t0 t1 t2), h, h' => @dom_ne_Om m (P t0 t1 t2) h.2.2.1 (trans h.2.2.2.2 h')
| P (P _ _ _) _ _, _, h => by simp [lt_P, not_lt_Z] at h

theorem isNF_Lim : ∀ n, isNF (Lim n) ∧ B Z (· < Lim n) (Lim n)
| 0 => ⟨trivial, trivial⟩
| n + 1 =>
  have ⟨h, h'⟩ := isNF_Lim n
  ⟨⟨h, trivial, trivial, trivial, trivial⟩, trivial, fun _ =>
    ⟨trivial, B_mono (fun _ h => trans h (s0_lt ..)) h', trivial⟩⟩

theorem isNF_of_isOT {a : T} (h : isOT a) : isNF a ∧ a < P (P Z Z Z) Z Z := by
  induction h with
  | base n => exact ⟨⟨trivial, (isNF_Lim n).1, trivial, (isNF_Lim n).2, trivial⟩, .inl trivial⟩
  | step s t _ ih =>
    have hd m : dom s ≠ .Om m := dom_ne_Om ih.1 ih.2
    refine ⟨isNF_fund ih.1 fun m e => (hd m e).elim, ?_⟩
    by_cases hs : s = Z
    · rw [hs]; trivial
    · exact trans (fundStep_lt ⟨hs, t, fun m e => (hd m e).elim, rfl⟩) ih.2

theorem isOT_of_transGen {a b : T} (h : Relation.TransGen fundStep b a) : isOT a → isOT b := by
  induction h with
  | single h => obtain ⟨_, t, _, rfl⟩ := h; exact .step _ t
  | tail _ h ih => obtain ⟨_, t, _, rfl⟩ := h; exact ih ∘ .step _ t

theorem exists_bound : ∀ x : T, ∃ n, ∀ m, n ≤ m → x < Lim m ∧ B Z (· < Lim m) x
| Z => ⟨1, fun | _ + 1, _ => ⟨trivial, trivial⟩⟩
| P a b c => by
  have ⟨n1, h1⟩ := exists_bound a
  have ⟨n2, h2⟩ := exists_bound b
  have ⟨n3, h3⟩ := exists_bound c
  exact ⟨n1 + n2 + n3 + 1, fun | m + 1, hm => ⟨.inl (h1 m (by omega)).1, (h3 _ (by omega)).2,
    fun _ => ⟨(h2 _ (by omega)).1, (h1 _ (by omega)).2, (h2 _ (by omega)).2⟩⟩⟩

theorem _root_.ExtendedBuchholz.isOT_iff {a : T} : isOT a ↔ isNF a ∧ a < P (P Z Z Z) Z Z := by
  refine ⟨isNF_of_isOT, fun ⟨h, h1⟩ => ?_⟩
  have ⟨n, hn⟩ : ∃ n, a < P Z (Lim n) Z := match a, h1 with
    | Z, _ => ⟨0, trivial⟩
    | P Z b _, _ => have ⟨n, hn⟩ := exists_bound b; ⟨n, lt_P1 (hn n (Nat.le_refl n)).1⟩
    | P (P _ _ _) _ _, h1 => by simp [lt_P, not_lt_Z] at h1
  exact isOT_of_transGen ((lt_iff_transGen (isNF_of_isOT (.base n)).1 h).1 hn) (.base n)

theorem isNF_of_isSubT {s y : T} (h : isSubT s y) : isNF y → isNF s := by
  induction h <;> simp_all [isNF]

theorem _root_.ExtendedBuchholz.isSubOT_iff_isNF (s : T) : isSubOT s ↔ isNF s := by
  refine ⟨fun ⟨_, hy, h⟩ => isNF_of_isSubT h (isNF_of_isOT hy).1, fun h => ?_⟩
  have ⟨n, hn⟩ := exists_bound s
  have ⟨h1, h2⟩ := hn n (Nat.le_refl n)
  have hw {t} : t ≤ Lim n → t < P (Lim n) s Z := (le_lt · (s0_lt ..))
  exact ⟨P Z (P (Lim n) s Z) Z, isOT_iff.2 ⟨⟨trivial, ⟨(isNF_Lim n).1, h, trivial, B_of_lt h h1,
    trivial⟩, trivial, ⟨trivial, fun _ => ⟨hw (.inl h1),
      B_mono (fun _ h => hw (.inl h)) (isNF_Lim n).2, B_mono (fun _ h => hw (.inl h)) h2⟩⟩,
    trivial⟩, .inl trivial⟩, .arg (.arg .refl)⟩

end T

#print axioms isOT_iff
#print axioms isSubOT_iff_isNF

end ExtendedBuchholz
