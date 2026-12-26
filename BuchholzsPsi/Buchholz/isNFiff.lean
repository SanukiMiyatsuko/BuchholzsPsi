import BuchholzsPsi.Buchholz.isNF

/-! 書き換えた `<`・`G`・`isNF` が元の定義と同値なことの証明。`Orig` の中が元の定義そのまま。 -/

namespace Buchholz

open T

namespace Orig
def comp : T → T → Ordering
| Z, Z => .eq
| Z, P _ _ _ => .lt
| P _ _ _, Z => .gt
| P s0 s1 s2, P t0 t1 t2 =>
  match compare s0 t0 with
  | .eq =>
    match comp s1 t1 with
    | .eq => comp s2 t2
    | o => o
  | o => o

abbrev oOrd : Ord T := ⟨comp⟩
abbrev oLT : LT T := @ltOfOrd T oOrd
abbrev oLE : LE T := @leOfOrd T oOrd

def head : T → T
| Z => Z
| P s0 s1 _ => P s0 s1 Z

def G (u : Nat) : T → List T
| Z => []
| P s0 s1 s2 =>
  G u s2 ++
  if u ≤ s0 then
    [s1] ++ G u s1
  else []

inductive isNF : T → Prop where
| z : isNF Z
| p (s0 : Nat) (s1 s2 : T) (hs1 : isNF s1) (hs2 : isNF s2)
  (h1 : ∀ x : T, x ∈ G s0 s1 → oLT.lt x s1)
  (h2 : oLE.le (head s2) (P s0 s1 Z)) :
  isNF (P s0 s1 s2)

theorem comp_eq : ∀ {s t : T}, comp s t = .eq ↔ s = t
| Z, Z => by simp [comp]
| Z, P _ _ _ => by simp [comp]
| P _ _ _, Z => by simp [comp]
| P s0 s1 s2, P t0 t1 t2 => by
  rw [comp, T.P.injEq, ← Nat.compare_eq_eq, ← @comp_eq s1, ← @comp_eq s2]
  cases compare s0 t0 <;> cases comp s1 t1 <;> simp

theorem lt_iff : ∀ {s t : T}, oLT.lt s t ↔ s < t
| Z, Z => ⟨nofun, fun h => absurd h (not_lt_Z _)⟩
| Z, P _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
| P _ _ _, Z => ⟨nofun, fun h => absurd h (not_lt_Z _)⟩
| P s0 s1 s2, P t0 t1 t2 => by
  rw [lt_P, ← @lt_iff s1, ← @lt_iff s2]
  change comp _ _ = .lt ↔ _ ∨ _ ∧ (comp _ _ = .lt ∨ _ ∧ comp _ _ = .lt)
  rw [comp, ← comp_eq, ← Nat.compare_eq_lt, ← Nat.compare_eq_eq]
  cases compare s0 t0 <;> cases comp s1 t1 <;> simp

theorem le_iff {s t : T} : oLE.le s t ↔ s ≤ t := by
  change (comp s t).isLE ↔ s < t ∨ _
  rw [← lt_iff, ← comp_eq]
  change _ ↔ comp s t = .lt ∨ _
  cases comp s t <;> simp

theorem G_iff {u : Nat} {x : T} : ∀ {t : T}, x ∈ G u t ↔ Buchholz.G u x t
| Z => by simp [G, Buchholz.G]
| P s0 s1 s2 => by
  simp only [G, Buchholz.G, List.mem_append, ← @G_iff u x s1, ← @G_iff u x s2]
  split <;> simp [*] <;> constructor <;> rintro (h | h) <;> simp [h]

theorem head_iff {s0 : Nat} {s1 s2 : T} (h : Buchholz.isNF s2) :
    oLE.le (head s2) (P s0 s1 Z) ↔ s2 < P s0 s1 s2 := by
  rw [le_iff]
  cases s2 with
  | Z => exact ⟨fun _ => trivial, fun _ => Z_le _⟩
  | P a b c =>
    have hc := h.2.2.2
    change _ ∨ _ ↔ _
    simp only [head, lt_P, T.P.injEq, hc, not_lt_Z]
    constructor
    · rintro ((h | ⟨h, h' | h'⟩) | h) <;> simp_all
    · rintro (h | ⟨h, h' | h'⟩) <;> simp_all

theorem isNF_iff : ∀ {t : T}, isNF t ↔ Buchholz.isNF t
| Z => ⟨fun _ => trivial, fun _ => .z⟩
| P s0 s1 s2 => by
  constructor
  · intro h
    cases h with
    | p _ _ _ hs1 hs2 h1 h2 =>
      have hs2 := isNF_iff.mp hs2
      exact ⟨isNF_iff.mp hs1, hs2, fun x hx => lt_iff.mp (h1 x (G_iff.mpr hx)), (head_iff hs2).mp h2⟩
  · rintro ⟨hs1, hs2, h1, h2⟩
    exact .p _ _ _ (isNF_iff.mpr hs1) (isNF_iff.mpr hs2) (fun x hx => lt_iff.mpr (h1 x (G_iff.mp hx)))
      ((head_iff hs2).mpr h2)
end Orig
#print axioms Orig.isNF_iff
#print axioms Orig.lt_iff

end Buchholz
