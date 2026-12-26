import BuchholzsPsi.SideMushroom.isOT

/-! 書き換えた定義が元の定義と同値なことの証明と、元の定義のままの五つの定理。
`Orig` の中の定義は元のまま（`fund` の停止性の証明だけ書き直した）。 -/

namespace SideMushroom

open T

namespace Orig

section
attribute [-instance] instLTT instLET decLt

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

local instance : Ord T := ⟨comp⟩

local instance oLT : LT T := ltOfOrd

local instance oLE : LE T := leOfOrd

def iter (F : T → T) : T → T
| Z => F Z
| P _ _ s2 => F (iter F s2)

def size : T → Nat
| Z => 0
| P _ t1 t2 => size t1 + size t2 + 1

inductive index_Prop (t : T) : T → Prop where
| Z_holds : index_Prop t Z
| P_holds (s0 : Nat) (s1 s2 : T) (h : P s0 s1 Z < t) (hrec : index_Prop t s2) :
  index_Prop t (P s0 s1 s2)

theorem index_Prop_P {t s1 s2 : T} {s0 : Nat} : index_Prop t (P s0 s1 s2) ↔ P s0 s1 Z < t ∧ index_Prop t s2 :=
  ⟨fun | .P_holds _ _ _ h h' => ⟨h, h'⟩, fun h => .P_holds _ _ _ h.1 h.2⟩

instance indexPropDecidable (t : T) : (s : T) → Decidable (index_Prop t s)
| Z => isTrue .Z_holds
| P _ _ s2 => have := indexPropDecidable t s2; decidable_of_iff _ index_Prop_P.symm

def drop (t : T) : T → T
| Z => Z
| P s0 s1 s2 =>
  if index_Prop t (P s0 s1 s2) then
    P s0 s1 s2
  else if s2 = Z then drop t s1
  else drop t s2

inductive Cof where
| zero
| one
| om
| Mah (l : Nat)
| Om (l : Nat) (s1 : T)
deriving DecidableEq

def dom : T → Cof
| Z => .zero
| P s0 s1 s2 =>
  if s2 = Z then
    match dom s1 with
    | .zero =>
      match s0 with
      | 0 => .one
      | l + 1 => .Mah l
    | .one => .om
    | .om => .om
    | .Mah l =>
      if s0 ≤ l then
        if s0 < l then
          .om
        else .Om l s1
      else .Mah l
    | .Om l l1 =>
      if P s0 s1 Z < P l l1 Z then
        .om
      else .Om l l1
  else dom s2

theorem dom_Om : ∀ {x : T} {l : Nat} {l1 : T}, dom x = .Om l l1 → size l1 < size x
| P a b Z, l, l1, h => by
  have ih := @dom_Om b l l1
  simp only [dom, ite_true] at h
  simp only [size]
  split at h
  · split at h <;> cases h
  · cases h
  · cases h
  · split at h
    · split at h <;> cases h; omega
    · cases h
  · rename_i h'
    split at h <;> cases h
    have := ih h'
    omega
| P a b (P i x y), l, l1, h => by
  have := @dom_Om (P i x y) l l1 (by simpa [dom] using h)
  simp only [size] at *; omega

def fund (s t : T) : T :=
  match s with
  | Z => Z
  | P s0 s1 s2 =>
    if s2 = Z then
      match _h1 : dom s1 with
      | .zero =>
        match s0 with
        | 0 => Z
        | _ + 1 => t
      | .one => iter (P s0 (fund s1 Z) ·) t
      | .om => P s0 (fund s1 t) Z
      | .Mah l =>
        if s0 ≤ l then
          if s0 < l then
            let F x := fund s1 (P l x Z)
            P s0 (iter F t) Z
          else t
        else P s0 (fund s1 t) Z
      | .Om l l1 =>
        if P s0 s1 Z < P l l1 Z then
          let F1 x := fund s1 (P l x Z)
          let F2 x := fund l1
            (if s0 < l then P l x Z
            else drop (P (l + 1) Z Z) x)
          let F := F1 ∘ F2
          P s0 (iter F t) Z
        else P s0 (fund s1 t) Z
    else P s0 s1 (fund s2 t)
termination_by size s
decreasing_by all_goals first | (simp only [size]; omega) | (have := dom_Om _h1; simp only [size]; omega)

def fundIndexOK (c : Cof) (t : T) : Prop :=
  match c with
  | .zero => False
  | .one => True
  | .om => True
  | .Mah l => t < P (l + 1) Z Z
  | .Om l l1 => t < P l l1 Z

def Dm (s t : T) := fundIndexOK (dom s) t

inductive isOT : T → Prop where
| base (n : Nat) : isOT (P 0 (P 0 (P n Z Z) Z) Z)
| step (s t : T) (h : isOT s) : isOT (fund s t)

inductive isSubT : T → T → Prop where
| refl (s : T) : isSubT s s
| arg {s : T} {a : Nat} {b c : T} : isSubT s b → isSubT s (P a b c)
| tail {s : T} {a : Nat} {b c : T} : isSubT s c → isSubT s (P a b c)

def isSubOT (s : T) : Prop := ∃ y : T, isOT y ∧ isSubT s y

def head : T → T
| Z => Z
| P s0 s1 _ => P s0 s1 Z

inductive isAF : T → Prop where
| z : isAF Z
| p (s0 : Nat) (s1 s2 : T) (hs1 : isAF s1) (hs2 : isAF s2)
    (h2 : head s2 ≤ P s0 s1 Z) : isAF (P s0 s1 s2)

def fst : T → Nat
| Z => 0
| P a _ _ => a

inductive Rch (l : Nat) : T → T → Prop where
| refl (r : T) : Rch l r r
| arg {r : T} {a : Nat} {b c : T} : Rch l r (P a b c) → l ≤ a → Rch l r b
| tail {r : T} {a : Nat} {b c : T} : Rch l r (P a b c) → l ≤ a → Rch l r c

inductive Step
| tl (a : Nat) (x : T)
| ar (a : Nat)

def Step.hd : Step → Nat
| .tl a _ => a
| .ar a => a

def plug : List Step → T → T
| [], N => N
| (.tl a x :: C), N => P a x (plug C N)
| (.ar a :: C), N => P a (plug C N) Z

def Good (l : Nat) (R x : T) : Prop := ∀ u v : T, Rch l x (P l u v) → u < R

inductive Fol : List Step → T → T → Prop where
| nil (t : T) : Fol [] t t
| tl {a : Nat} {x r e : T} {E : List Step} : Fol E r e → Fol (Step.tl a x :: E) (P a x r) e
| ar {a : Nat} {y z e : T} {E : List Step} : Fol E y e → Fol (Step.ar a :: E) (P a y z) e

def InvT : T → Prop
| Z => True
| P a b c => InvT b ∧ InvT c ∧ ∀ l, a < l → Good l b b

def CondU (l : Nat) (u : T) : List Step → Prop
| [] => True
| (Step.tl _ _ :: E) => CondU l u E
| (Step.ar a :: E) => (a = l → u ≤ plug E (P l u Z)) ∧ CondU l u E

def JU (l : Nat) (B : T) : Prop :=
  ∀ (w : T) (E D : List Step) (u v κ : T),
    Rch (l + 1) B w → fst w ≤ l → (∀ s ∈ E, l ≤ s.hd) → Fol E w (P l u v) →
    (∀ s ∈ D, l < s.hd) → Fol D u κ → fst κ ≤ l →
    CondU l u E → B < plug D (P (l + 1) Z Z) → κ ≤ w

def JTU : T → Prop
| Z => True
| P a b c => JTU b ∧ JTU c ∧ ∀ l, a ≤ l → JU l b

def isNF (x : T) : Prop := isAF x ∧ InvT x ∧ JTU x

/-! 元の有限の判定。 -/

namespace isNF

def walk {α : Type} (lo : Nat) (next : α → Step → α) (p : α → T → Bool) : T → α → Bool
  | Z, z => p z Z
  | P i b c, z => p z (P i b c) && (if lo ≤ i then
      walk lo next p b (next z (.ar i)) && walk lo next p c (next z (.tl i b)) else true)

def nodes {α : Type} (lo : Nat) (next : α → Step → α) (p : α → Nat → T → T → Bool) :=
  walk lo next fun z y => match y with
    | Z => true
    | P i u v => p z i u v

def lower (n : Nat) (s : Step) := min n s.hd

def upper (a : Nat) (b : T) : Bool :=
  nodes (a+1) lower (fun k l u _ => decide (a < l → l ≤ k → u < b)) b (fst b)

def decCond (l : Nat) (u : T) : (E : List Step) → Decidable (CondU l u E)
  | [] => isTrue trivial
  | .tl _ _ :: E => decCond l u E
  | .ar i :: E =>
    letI := decCond l u E
    inferInstanceAs (Decidable ((i = l → u ≤ plug E (P l u Z)) ∧ CondU l u E))

def extend (f : T → T) (s : Step) (x : T) := f (plug [s] x)

def leaves (b w u : T) : Bool :=
  let l := fst w
  walk (l+1) extend (fun f κ => if fst κ ≤ l then
    decide (κ ≤ w) || decide (¬ b < f (P (l+1) Z Z)) else true) u id

def push (R : List Step) (s : Step) := s :: R

def jumps (a : Nat) (b : T) : Bool :=
  walk (a+1) lower (fun k w =>
    let l := fst w
    if a ≤ l ∧ l+1 ≤ k then
      nodes l push (fun R i u _ => if i = l then
        leaves b w u || (letI := decCond l u R.reverse; decide (¬ CondU l u R.reverse))
        else true) w []
    else true) b (fst b+1)

def check : T → Bool
  | Z => true
  | P a b c => check b && (check c && (decide (head c ≤ P a b Z) && (upper a b && jumps a b)))

end isNF

def SubOT := {s : T // isSubOT s}

namespace SubOT

instance : LT SubOT := ⟨fun x y => x.val < y.val⟩

def fundStep (x y : SubOT) : Prop := ∃ t : T, Dm y.1 t ∧ x.1 = fund y.1 t

end SubOT

end

/-! ## 順序・基本列・OT -/

theorem comp_eq : ∀ {s t : T}, comp s t = .eq ↔ s = t
| Z, Z => by simp [comp]
| Z, P _ _ _ => by simp [comp]
| P _ _ _, Z => by simp [comp]
| P s0 s1 s2, P t0 t1 t2 => by
  rw [comp, T.P.injEq, ← @comp_eq s1, ← @comp_eq s2, ← Nat.compare_eq_eq]
  cases compare s0 t0 <;> cases comp s1 t1 <;> simp

theorem lt_iff : ∀ {s t : T}, oLT.lt s t ↔ s < t
| Z, Z => ⟨nofun, fun h => (not_lt_Z _ h).elim⟩
| Z, P _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
| P _ _ _, Z => ⟨nofun, fun h => (not_lt_Z _ h).elim⟩
| P s0 s1 s2, P t0 t1 t2 => by
  rw [lt_P, ← @lt_iff s1, ← @lt_iff s2, ← Nat.compare_eq_lt, ← Nat.compare_eq_eq]
  change comp _ _ = .lt ↔ _ ∨ _ ∧ (comp _ _ = .lt ∨ _ ∧ comp _ _ = .lt)
  rw [comp, ← comp_eq]
  cases compare s0 t0 <;> cases comp s1 t1 <;> simp

theorem le_iff {s t : T} : oLE.le s t ↔ s ≤ t := by
  change (comp s t).isLE ↔ s < t ∨ _
  rw [← lt_iff, ← comp_eq]
  change _ ↔ comp s t = .lt ∨ _
  cases comp s t <;> simp

theorem iter_eq (F : T → T) : ∀ t, iter F t = SideMushroom.iter F (F Z) t
| Z => rfl
| P _ _ t => congrArg F (iter_eq F t)

theorem it_eq (l : Nat) (K : T → T) : ∀ t, iter (fun x => K (P l x Z)) t =
    K (SideMushroom.iter (fun w => P l (K w) Z) (P l Z Z) t)
| Z => rfl
| P _ _ t => congrArg (fun x => K (P l x Z)) (it_eq l K t)

theorem index_iff {l : Nat} : ∀ {t}, SideMushroom.isNF t → t < M l → index_Prop (M l) t
| Z, _, _ => .Z_holds
| P _ _ _, h, h' => .P_holds _ _ _ (lt_iff.2 (.inl (h'.resolve_right (·.2.elim (not_lt_Z _) (not_lt_Z _ ·.2)))))
    (index_iff h.2.1 (T.trans h.2.2.1 h'))

theorem drop_cx {l L A p q y} (h : Fw (l + 1) L A p q) (h0 : y ≠ Z) (hy : index_Prop (M l) y) : A y ≠ Z ∧
    drop (M l) (A y) = y := by
  induction h with
  | nil => cases y with
    | Z => exact absurd rfl h0
    | P => exact ⟨h0, ite_eq_left hy⟩
  | c1 h _ _ ih => exact ⟨nofun, by rw [drop, ite_eq_right fun h' =>
      nn (idx_lt (lt_iff.1 (index_Prop_P.1 h').1)) h, ite_eq_left rfl, ih.2]⟩
  | c2 h _ ih => exact ⟨nofun, by rw [drop, ite_eq_right fun h' => nn (idx_lt (lt_iff.1 (index_Prop_P.1 h').1)) h,
      ite_eq_right ih.1, ih.2]⟩

theorem index_cx {l L X Y E p q} (h : Fw l L E p q) (hN : SideMushroom.isNF (E (P l X Z))) (hM : E (P l X Z) < M l) :
    E (P l Y Z) ≠ Z ∧ index_Prop (M l) (E (P l Y Z)) := by
  have h0 {a b} (h : a ≤ l) : oLT.lt (P a b Z) (M l) := lt_iff.2 (.inl (Nat.lt_succ_of_le h))
  induction h with
  | nil => exact ⟨nofun, .P_holds _ _ _ (h0 .refl) .Z_holds⟩
  | c1 _ _ _ ih => exact ⟨nofun, .P_holds _ _ _ (h0 (Nat.le_of_lt_succ (idx_lt hM))) .Z_holds⟩
  | c2 _ _ ih => exact ⟨nofun, .P_holds _ _ _ (h0 (Nat.le_of_lt_succ (idx_lt hM)))
      (ih hN.2.1 (T.trans hN.2.2.1 hM)).2⟩

def cof : D → Cof
| .zero => .zero
| .one _ => .one
| .om _ => .om
| .Mah l _ => .Mah l
| .Om l h _ _ => .Om l (h (M l))

def val (d : D) (t : T) : T :=
  match d with
  | .zero => Z
  | .one x => x
  | .om f | .Mah _ f => f t
  | .Om _ _ A E => A (E t)

theorem map_eq (a : Nat) (g : T → T) : ∀ d : D, cof (d.map a g) = cof d ∧
    (cof d ≠ .zero → ∀ t, val (d.map a g) t = g (val d t))
| .zero => ⟨rfl, fun h => (h rfl).elim⟩
| .one _ | .om _ | .Mah _ _ => ⟨rfl, fun _ _ => rfl⟩
| .Om l _ _ _ => by
  simp only [D.map]
  split
  · subst a; exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

theorem df_Om : ∀ {x : T} {l h A E}, SideMushroom.isNF x → df x = .Om l h A E → df (h (M l)) = .Mah l h
| P a b Z, l, h, A, E, hN, e => by
  have ih l h A E := @df_Om b l h A E hN.1
  have hg := T.good hN.1
  simp only [df] at e
  revert ih e hg
  cases hb : df b with
  | zero => cases a <;> (intro e _; cases e)
  | one | om => intro e _; cases e
  | Mah l f =>
    intro e _ ⟨_, h⟩
    dsimp only at e
    split at e
    · cases e
    · split at e <;> cases e; exact h ▸ hb
  | Om l h A E =>
    intro e ih _
    simp only [D.map] at e
    split at e
    · cases e
    · split at e
      · cases e
      · split at e <;> cases e <;> exact ih _ _ _ _ rfl
| P a b (P i x y), l, h, A, E, hN, e => by
  have ih l h A E := @df_Om (P i x y) l h A E hN.2.1
  have e : (df (P i x y)).map a (P a b) = _ := e
  revert ih e
  cases df (P i x y) with
  | zero | one | om | Mah => exact fun _ => nofun
  | Om l h A E =>
    intro ih e
    simp only [D.map] at e
    split at e <;> cases e <;> exact ih _ _ _ _ rfl

/-- 標準形の上では `dom`・`fund` は `df` から読み取ったものと一致する。 -/
theorem df_eq : ∀ {s : T}, SideMushroom.isNF s → dom s = cof (df s) ∧ ∀ t, fund s t = val (df s) t
| Z, _ => ⟨rfl, fun t => by simp [fund, val, df]⟩
| P a b Z, hN => by
  have ⟨h1, h2⟩ := df_eq hN.1
  have hg := T.good hN.1
  have key : dom (P a b Z) = cof (df (P a b Z)) := by
    simp only [dom, df, ite_true, h1]
    revert hg
    cases df b with
    | zero => cases a <;> exact fun _ => rfl
    | one | om => exact fun _ => rfl
    | Mah l f =>
      intro ⟨_, h'⟩
      obtain h | rfl | h := Nat.lt_trichotomy a l
      · simp [cof, h, Nat.le_of_lt h]
      · simp [cof, h']
      · simp [cof, Nat.not_le_of_lt h, Nat.lt_asymm h, Nat.ne_of_gt h]
    | Om l h' A E =>
      intro _
      simp only [cof, lt_iff, lt_P, irrefl, and_false, or_false]
      by_cases h : a < l
      · simp [h]
      by_cases h1 : a = l ∧ b < h' (M l)
      · simp [h1]
      · simp only [h, h1, or_self, ite_false]; exact (map_eq a (P a · Z) (.Om l h' A E)).1.symm
  refine ⟨key, fun t => ?_⟩
  rw [fund.eq_def]
  simp only [ite_true, df, h2]
  split <;> rename_i h <;> rw [h1] at h <;> revert hg <;> generalize e : df b = d at h ⊢ <;> cases d <;> cases h
  · intro _; cases a <;> rfl
  · intro _; exact iter_eq _ _
  · intro _; rfl
  · rename_i l f
    intro _
    obtain h | rfl | h := Nat.lt_trichotomy a l
    · simp [h, Nat.le_of_lt h, val, it_eq]
    · simp [val]
    · simp [Nat.not_le_of_lt h, Nat.lt_asymm h, Nat.ne_of_gt h, val]
  · rename_i l h A E
    intro ⟨⟨hg, hA, hE, hM, hh⟩, hb⟩
    have hNP : SideMushroom.isNF (E (P l (h (M l)) Z)) := (hA _).nf (hb ▸ hN.1)
    have hNL := ((hE _).nf hNP).1
    have hs : T.size (h (M l)) < T.size b := hb ▸ Nat.lt_of_succ_le ((hg (P l (h (M l)) Z)).size_le)
    have h3 := (df_eq hNL).2
    rw [df_Om hN.1 e] at h3
    have h0 : (oLT.lt (P a b Z) (P l (h (M l)) Z)) ↔ a < l ∨ a = l ∧ b < h (M l) := by simp [lt_iff, lt_P, irrefl]
    simp only [h0]
    by_cases h1 : a < l
    · simp only [h1, true_or, ite_true, val, h3]
      exact congrArg (P a · Z) (it_eq l (fun w => A (E (P l (h w) Z))) t)
    by_cases h2 : a = l ∧ b < h (M l)
    · have hd Y := index_cx (Y := Y) (hE Z) hNP (hM _)
      have key : ∀ t, iter ((fun x => A (E (P l x Z))) ∘ fun x => h (drop (M l) x)) t =
          A (SideMushroom.iter (fun x => E (P l (h x) Z)) (E (P l (h Z) Z)) t) := fun t => by
        induction t with
        | Z => rfl
        | P _ _ t _ ih =>
          have ⟨X, hX⟩ : ∃ X, SideMushroom.iter (fun x => E (P l (h x) Z)) (E (P l (h Z) Z)) t = E (P l X Z) := by cases t <;> exact ⟨_, rfl⟩
          simp only [iter, ih, SideMushroom.iter, hX, Function.comp, (drop_cx (hA Z) (hd X).1 (hd X).2).2]
      obtain ⟨rfl, h2⟩ := h2
      simp only [h2, h3, val, Nat.lt_irrefl, ite_false, ite_true, or_true, and_self]
      exact congrArg (P a · Z) (key t)
    · simp only [h1, h2, or_self, ite_false]; exact ((map_eq a (P a · Z) (.Om l h A E)).2 nofun t).symm
| P a b (P i x y), hN => by
  have ⟨h1, h2⟩ := df_eq hN.2.1
  have hg := T.good hN.2.1
  have hd : df (P a b (P i x y)) = (df (P i x y)).map a (P a b) := rfl
  constructor
  · rw [dom.eq_def]; simp [h1, hd, map_eq]
  · intro t
    rw [fund.eq_def, hd, (map_eq _ _ _).2 (fun h => by revert hg h; cases df (P i x y) <;> nofun)]
    simp [h2]
termination_by s => T.size s
decreasing_by all_goals simp only [T.size] at *; omega

theorem fund_eq {s : T} (h : SideMushroom.isNF s) (t : T) : fund s t = SideMushroom.fund s t := (df_eq h).2 t

theorem Dm_iff {s : T} (h : SideMushroom.isNF s) (t : T) : Dm s t ↔ SideMushroom.Dm s t := by
  rw [Dm, SideMushroom.Dm, (df_eq h).1]
  cases df s <;> first | exact .rfl | exact lt_iff

theorem isOT_iff {s : T} : isOT s ↔ SideMushroom.isOT s := by
  constructor <;> intro h <;> induction h with
  | base n => exact .base n
  | step s t _ ih => ?_
  · exact fund_eq ih.nf.1 t ▸ .step s t ih
  · exact fund_eq (SideMushroom.isOT.nf ‹_›).1 t ▸ .step s t ih

theorem isSubT_iff {s t : T} : isSubT s t ↔ SideMushroom.isSubT s t := by
  constructor <;> intro h <;> induction h <;> first | exact .refl _ | exact .arg ‹_› | exact .tail ‹_›

theorem isSubOT_iff {s : T} : isSubOT s ↔ SideMushroom.isSubOT s :=
  exists_congr fun _ => and_congr isOT_iff isSubT_iff

/-- 元の定義での `fund_cofinal`。 -/
theorem fund_cofinal : ∀ s x : T, isOT s → isOT x → oLT.lt x s → ∃ t : T, Dm s t ∧ oLE.le x (fund s t) := by
  intro s x hs hx h
  have hs := isOT_iff.1 hs
  simp only [Dm_iff hs.nf.1, le_iff, fund_eq hs.nf.1]
  exact SideMushroom.fund_cofinal s x hs (isOT_iff.1 hx) (lt_iff.1 h)

namespace SubOT

/-- 元の定義での `SubOT.wellFounded`。 -/
theorem wellFounded : WellFounded fun a b : SubOT => a < b :=
  Subrelation.wf (r := InvImage (· < ·) fun a : SubOT => (⟨a.1, isSubOT_iff.1 a.2⟩ : SideMushroom.SubOT))
    (fun h => lt_iff.1 h) (InvImage.wf _ SideMushroom.SubOT.wellFounded)

/-- 元の定義での `SubOT.fundStep_wellFounded`。 -/
theorem fundStep_wellFounded : WellFounded fundStep :=
  Subrelation.wf (fun {_ y} ⟨t, h, e⟩ =>
      have hy := (SideMushroom.isNF_iff_isSubOT _).2 (isSubOT_iff.1 y.2)
      ⟨t, (Dm_iff hy t).1 h, e.trans (fund_eq hy t)⟩)
    (InvImage.wf (fun a : SubOT => (⟨a.1, isSubOT_iff.1 a.2⟩ : SideMushroom.SubOT)) SideMushroom.SubOT.fundStep_wellFounded)

end SubOT

/-! ## 標準形 -/

section
variable {l m : Nat} {β S φ : T → Prop} {L : (T → T) → Prop} {X x y κ κ' u v w b : T} {C D : T → T}

theorem fst_le : fst x ≤ l ↔ x < M l := by
  cases x with
  | Z => exact ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩
  | P => exact ⟨fun h => .inl (Nat.lt_succ_of_le h), fun h => Nat.le_of_lt_succ (idx_lt h)⟩

theorem Rch.cons {a : Nat} {z} (h : l ≤ a) : ∀ {κ}, (z = x ∨ z = y) → Rch l z κ → Rch l (P a x y) κ
| _, hz, .refl _ => hz.elim (· ▸ .arg (.refl _) h) (· ▸ .tail (.refl _) h)
| _, hz, .arg h1 h2 => .arg (cons h hz h1) h2
| _, hz, .tail h1 h2 => .tail (cons h hz h1) h2

theorem Rch_iff : Rch l x κ ↔ ∃ C, Fw l Tt C x κ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_, .nil⟩
    | arg _ h ih => exact ih.elim fun C hC => ⟨_, hC.join (fun _ _ => trivial) (.c1 h (fun _ => trivial) .nil)⟩
    | tail _ h ih => exact ih.elim fun C hC => ⟨_, hC.join (fun _ _ => trivial) (.c2 h .nil)⟩
  · intro ⟨C, h⟩
    induction h with
    | nil => exact .refl _
    | c1 h _ _ ih => exact .cons h (.inl rfl) ih
    | c2 h _ ih => exact .cons h (.inr rfl) ih

/-- `CondU` に対応する、文脈の条件。 -/
abbrev Lu (l : Nat) (u : T) : (T → T) → Prop := fun C => u ≤ C (P l u Z)

theorem Fol_fw : ∀ {E x}, Fol E x κ → (∀ s ∈ E, l ≤ s.hd) → CondU l u E → Fw l (Lu l u) (plug E) x κ
| [], _, .nil _, _, _ => .nil
| .ar _ :: _, _, .ar h, h1, h2 => .c1 (h1 _ (.head _)) (fun e => le_iff.1 (h2.1 e)) (Fol_fw h (fun s hs =>
    h1 s (.tail _ hs)) h2.2)
| .tl _ _ :: _, _, .tl h, h1, h2 => .c2 (h1 _ (.head _)) (Fol_fw h (fun s hs => h1 s (.tail _ hs)) h2)

theorem CondU_Z : ∀ {E}, CondU l Z E
| [] => trivial
| .ar _ :: _ => ⟨fun _ => le_iff.2 (Z_le _), CondU_Z⟩
| .tl _ _ :: E => CondU_Z (E := E)

theorem wk {L'} (hL : ∀ C, L C → L' C) (h : Fw l L C x κ) : Fw l L' C x κ := h.join (E := id) hL .nil

theorem Fw_fol (h : Fw l (Lu l u) C x κ) : ∃ E, C = plug E ∧ Fol E x κ ∧ (∀ s ∈ E, l ≤ s.hd) ∧ CondU l u E := by
  induction h with
  | nil => exact ⟨[], rfl, .nil _, nofun, trivial⟩
  | @c1 a _ _ _ _ h h' _ ih =>
    obtain ⟨E, rfl, h1, h2, h3⟩ := ih
    exact ⟨.ar a :: E, rfl, .ar h1, List.forall_mem_cons.2 ⟨h, h2⟩, fun e => le_iff.2 (h' e), h3⟩
  | @c2 a b _ _ _ h _ ih =>
    obtain ⟨E, rfl, h1, h2, h3⟩ := ih
    exact ⟨.tl a b :: E, rfl, .tl h1, List.forall_mem_cons.2 ⟨h, h2⟩, h3⟩

/-- `JU` の条件のうち、`κ` から先の道についての部分。 -/
def Car (l : Nat) (B w κ : T) : Prop := ∀ {u v C D κ'}, Fw l (Lu l u) C κ (P l u v) → Fw (l + 1) Tt D u κ' →
  κ' < M l → B < D (M l) → κ' ≤ w

theorem JU_iff {B : T} : JU l B ↔ ∀ {C w}, Fw (l + 1) Tt C B w → w < M l → Car l B w w := by
  constructor
  · intro h C w hC hw u v C D κ h1 h2 h3 h4
    obtain ⟨E, rfl, h5, h6, h7⟩ := Fw_fol h1
    obtain ⟨F, rfl, h8, h9, _⟩ := Fw_fol (u := Z) (wk (fun _ _ => Z_le _) h2)
    exact le_iff.1 (h w E F u v κ (Rch_iff.2 ⟨_, hC⟩) (fst_le.2 hw) h6 h5 h9 h8 (fst_le.2 h3) h7 (lt_iff.2 h4))
  · intro h w E D u v κ h1 h2 h3 h4 h5 h6 h7 h8 h9
    have ⟨C, hC⟩ := Rch_iff.1 h1
    exact le_iff.2 (h hC (fst_le.1 h2) (Fol_fw h4 h3 h8) (wk (fun _ _ => trivial) (Fol_fw h6 h5 CondU_Z)) (fst_le.1 h7)
      (lt_iff.1 h9))


theorem Fw_le (h : Fw l L C x κ) (hX : X ≤ κ) : C X ≤ x := by
  induction h with
  | nil => exact hX
  | c1 _ _ _ ih => exact le_le (le_P1 (ih hX)) (le_P2 (Z_le _))
  | c2 _ _ ih => exact le_P2 (ih hX)

theorem leaf_H (hκ : κ < M l) (h : H l β S Tt κ) : S κ ∨ κ < P l Z Z := by
  cases κ with
  | Z => exact .inr trivial
  | P i x y =>
    obtain h1 | rfl := Nat.lt_or_eq_of_le (P_M.1 hκ)
    · exact .inr (.inl h1)
    · exact .inl (h.2 rfl trivial).1

theorem Car_H {B : T} (hC : Fw l (Lu l u) C x (P l u v)) (hD : Fw (l + 1) Tt D u κ) (hκ : κ < M l) (hB : B < D (M l))
    (hS : Dn S) :
    ∀ {φ}, Up φ → φ (C (M l)) → H l (B < ·) S φ x → S κ ∨ κ < P l Z Z := by
  have h1 {b c φ} (hφ : Up φ) (h : φ (P l b c)) : φ (M l) := hφ (P l b c) _ (.inl (.inl .refl)) h
  generalize hz : P l u v = z at hC
  induction hC with
  | nil =>
    intro φ _ hM g
    subst hz
    exact leaf_H hκ (G_iff.1 (g.2 rfl hM).2.1 _ _ hD hκ hB)
  | @c1 a C x _ _ ha hu hC ih =>
    subst hz
    intro φ hφ hM g
    obtain h | rfl := Nat.lt_or_eq_of_le ha
    · exact ih rfl hφ.P1 hM (g.1 h).1
    have g := (g.2 rfl (h1 hφ hM)).2.1
    obtain h | h := total B (C (M l))
    · exact ih rfl (fun _ _ h h' => lt_le h' h) h g
    · have h2 := T.trans (hC.lt (X := M l) (.inl .refl)) (le_lt h hB)
      have ⟨κ', h3, h4, _, h5⟩ := hD.btw (le_le (hu rfl) (Fw_le hC (le_P2 (Z_le v)))) (.inl h2)
      exact (leaf_H (h5 h2) (G_iff.1 g _ _ h3 (h5 h2) hB)).imp (hS _ _ h4) (le_lt h4)
  | c2 ha _ ih =>
    subst hz
    intro φ hφ hM g
    obtain h | rfl := Nat.lt_or_eq_of_le ha
    · exact ih rfl hφ.P2 hM (g.1 h).2
    · exact ih rfl Up.top trivial (g.2 rfl (h1 hφ hM)).2.2

theorem Car_J {B : T} (hJ : J l (B < ·) B) (hC : Fw (l + 1) Tt C B w) (hw : w < M l) : Car l B w w :=
    fun h1 h2 h3 h4 =>
  (Car_H h1 h2 h3 h4 (fun _ _ => le_le) .top trivial (J_leaf hJ hC hw)).elim id fun h =>
    .inl (lt_le h (h1.ge (ge_P .refl)))

theorem J_Car {B : T} : ∀ n {κ k}, T.size κ ≤ n → n ≤ T.size w → SideMushroom.isNF κ → κ < M l → k κ → κ ≤ w → Car l B w κ →
    G l (B < ·) k (fun _ => (· < w)) Tt κ
| _, Z, _, _, _, _, _, _, _, _ => trivial
| n + 1, P i x y, k, hs, hn, hN, hκ, hk, hw, hc => by
  have hy := lt_le hN.2.2.1 hw
  simp only [T.size] at hs
  refine ⟨(nn · (P_M.1 hκ)), fun e _ => ⟨hk, G_iff.2 fun D κ1 hD hκ1 hB => ?_, ?_⟩⟩ <;> subst i
  · have h1 := hc .nil hD hκ1 hB
    have hs1 := hD.size_le
    have h1 : κ1 < w := h1.resolve_right fun e => by subst e; omega
    refine J_Car n (by omega) (by omega) (hD.nf hN.1) hκ1 h1 (.inl h1) fun {u v C D' κ'} hC hD' hκ' hB' => ?_
    obtain h2 | h2 := (total (D (C (P l u Z))) u).symm
    · exact hc (.c1 .refl (fun _ => h2) (C := fun t => D (C t)) (hD.low.join (L := fun _ => False) (fun _ => False.elim) hC))
        hD' hκ' hB'
    obtain h3 | h3 := total x u
    · exact le_le (Car_J hN.2.2.2.2 hD hκ1 hC hD' hκ' (T.trans h3 (hD'.lt hκ'))) (.inl h1)
    have ⟨e, h4, h5, _⟩ := (hD.at (C (P l u Z))).btw (.inl h2) (.inl (le_lt h3 (hD.lt hκ1)))
    have h6 : e ≤ κ1 := (total κ1 e).resolve_left fun h => absurd_le (hD.lt h) (le_le (Fw_le h4 (.inr rfl)) h3)
    have ⟨e', h7, h8, h9, _⟩ :=
      (hC.at (P l u Z)).btw h5 (.inl (le_lt h6 (hC.lt (lt_P2 (top_lt .refl : v < P (top v) Z Z)))))
    obtain ⟨e2, rfl, _⟩ := btw2 h8 h9
    have := h4.size_le; have := h7.size_le
    simp only [T.size] at this
    exact (by omega : False).elim
  · exact J_Car n (by omega) (by omega) hN.2.1 (T.trans hN.2.2.1 hκ) hy (.inl hy) fun h1 h2 h3 h4 =>
      hc (.c2 .refl h1) h2 h3 h4

theorem JU_iff_J {B : T} (hN : SideMushroom.isNF B) : JU l B ↔ J l (B < ·) B :=
  JU_iff.trans ⟨fun h => G_iff.2 fun _ _ hC hw _ =>
    (G_at hw).2 fun _ => ⟨fun _ => trivial, J_Car _ .refl .refl (hC.nf hN) hw trivial (.inr rfl) (h hC hw)⟩,
    fun h _ _ => Car_J h⟩

theorem Good_iff {R : T} : ∀ {x φ}, SideMushroom.isNF x → Good l R x → H l Tt (· < P l R Z) φ x
| Z, _, _, _ => trivial
| P i x y, _, hN, h => by
  have hx (hi : l ≤ i) : Good l R x := fun u v h' => h u v (.cons hi (.inl rfl) h')
  have hy (hi : l ≤ i) : Good l R y := fun u v h' => h u v (.cons hi (.inr rfl) h')
  exact ⟨fun hi => ⟨Good_iff hN.1 (hx (Nat.le_of_lt hi)), Good_iff hN.2.1 (hy (Nat.le_of_lt hi))⟩, fun e _ => by
    subst i; exact ⟨lt_P1 (lt_iff.1 (h x y (.refl _))), Good_iff hN.1 (hx .refl), Good_iff hN.2.1 (hy .refl)⟩⟩

theorem Good_of {R : T} (h : H l Tt (· < P l R Z) Tt x) : Good l R x := fun _ _ h' =>
  have ⟨_, hF⟩ := Rch_iff.1 h'
  lt_iff.2 (lt_P1' ((hF.path .top (fun _ _ => trivial) (.inl .refl) .top trivial h).2 rfl trivial).1)

theorem head_iff {a : Nat} {b c : T} (h : SideMushroom.isNF c) : oLE.le (head c) (P a b Z) ↔ c < P a b c := by
  rw [le_iff]
  cases c with
  | Z => exact ⟨fun _ => trivial, fun _ => Z_le _⟩
  | P i x y =>
    rw [head, le_P, lt_P]
    exact ⟨.imp id (.imp id (.imp id fun e => ⟨e.1, h.2.2.1⟩)), .imp id (.imp id (.imp id fun e => ⟨e.1, .inr rfl⟩))⟩

theorem isNF_iff : ∀ {x : T}, isNF x ↔ SideMushroom.isNF x
| Z => ⟨fun _ => trivial, fun _ => ⟨.z, trivial, trivial⟩⟩
| P a b c => by
  constructor
  · intro ⟨h, ⟨i1, i2, i3⟩, j1, j2, j3⟩
    cases h with
    | p _ _ _ h1 h2 h3 =>
      have hb := isNF_iff.1 ⟨h1, i1, j1⟩
      have hc := isNF_iff.1 ⟨h2, i2, j2⟩
      exact ⟨hb, hc, (head_iff hc).1 h3, fun l hl => Good_iff hb (i3 l hl), (JU_iff_J hb).1 (j3 a .refl)⟩
  · intro ⟨hb, hc, h, hH, hJ⟩
    have ⟨h1, i1, j1⟩ := isNF_iff.2 hb
    have ⟨h2, i2, j2⟩ := isNF_iff.2 hc
    exact ⟨.p _ _ _ h1 h2 ((head_iff hc).2 h), ⟨i1, i2, fun l hl => Good_of (hH l hl)⟩, j1, j2, fun l hl =>
      (JU_iff_J hb).2 ((Nat.lt_or_eq_of_le hl).elim (fun hl => J_good hb (hH l hl)) (· ▸ hJ))⟩

end

/-- 元の定義での `isNF_iff_isSubOT`。 -/
theorem isNF_iff_isSubOT (x : T) : isNF x ↔ isSubOT x :=
  isNF_iff.trans ((SideMushroom.isNF_iff_isSubOT x).trans isSubOT_iff.symm)

/-! ## 有限の判定 -/

section
attribute [-instance] instLTT instLET decLt
local instance : Ord T := ⟨comp⟩
attribute [local instance] oLT oLE

namespace isNF

theorem guard_iff (p : Prop) [Decidable p] (b : Bool) :
    (if p then b else true) = true ↔ (p → b = true) := by by_cases h : p <;> simp [h]

theorem Rch_Fol {l : Nat} {r e : T} (h : Rch l r e) : ∃ E : List Step, (∀ s ∈ E, l ≤ s.hd) ∧ Fol E r e :=
  have ⟨_, h⟩ := Rch_iff.1 h
  have ⟨E, _, f, he, _⟩ := Fw_fol (wk (fun _ _ => Z_le _) h)
  ⟨E, he, f⟩

theorem Fol_Rch {l : Nat} {E : List Step} {w e : T} (f : Fol E w e) (h : ∀ s ∈ E, l ≤ s.hd) : Rch l w e :=
  Rch_iff.2 ⟨_, wk (fun _ _ => trivial) (Fol_fw f h CondU_Z)⟩

theorem fol_low {l : Nat} {X u v : T} {E : List Step} (h : Fol E X (P l u v)) (h' : ∀ s ∈ E,
    l ≤ s.hd) (lt : fst X < l) :
    False := by
  cases h with
  | nil => exact Nat.lt_irrefl _ lt
  | tl | ar => exact Nat.not_le.mpr lt (h' _ (.head _))

theorem walk_iff {α : Type} (lo : Nat) (next : α → Step → α) (p : α → T → Bool) (x : T) (z : α) :
    walk lo next p x z = true ↔ ∀ E y, Fol E x y → (∀ s ∈ E, lo ≤ s.hd) → p (E.foldl next z) y = true := by
  induction x generalizing z with
  | Z =>
    exact ⟨fun h _ _ f _ => by cases f; exact h, fun h => h [] Z (.nil _) (by simp)⟩
  | P i b c ib ic =>
    rw [walk, Bool.and_eq_true, guard_iff, Bool.and_eq_true, ib, ic]
    constructor
    · rintro ⟨h,k⟩ E y f d
      cases f with
      | nil => exact h
      | ar g => obtain ⟨hi,e⟩ := List.forall_mem_cons.mp d; exact (k hi).1 _ _ g e
      | tl g => obtain ⟨hi,e⟩ := List.forall_mem_cons.mp d; exact (k hi).2 _ _ g e
    · exact fun h => ⟨h _ _ (.nil _) (by simp), fun hi =>
        ⟨fun _ _ g d => h _ _ (.ar g) (List.forall_mem_cons.mpr ⟨hi,d⟩),
         fun _ _ g d => h _ _ (.tl g) (List.forall_mem_cons.mpr ⟨hi,d⟩)⟩⟩

theorem nodes_iff {α : Type} (lo : Nat) (next : α → Step → α) (p : α → Nat → T → T → Bool)
    (x : T) (z : α) : nodes lo next p x z = true ↔ ∀ E i u v, Fol E x (P i u v) →
    (∀ s ∈ E, lo ≤ s.hd) → p (E.foldl next z) i u v = true := by
  rw [nodes,walk_iff]
  exact ⟨fun h E i u v => h E (P i u v), fun h E y f d => by cases y; rfl; exact h _ _ _ _ f d⟩

theorem lower_iff {l : Nat} (E : List Step) (n : Nat) :
    l ≤ E.foldl lower n ↔ l ≤ n ∧ ∀ s ∈ E, l ≤ s.hd := by
  induction E generalizing n with
  | nil => simp
  | cons s E ih => rw [List.foldl_cons,ih,lower,Nat.le_min,List.forall_mem_cons,and_assoc]

theorem upper_iff (a : Nat) (b : T) : upper a b = true ↔ ∀ l, a < l → Good l b b := by
  simp only [upper,nodes_iff,decide_eq_true_eq,lower_iff]
  constructor
  · intro h l ha u v r
    obtain ⟨E,he,f⟩ := Rch_Fol r
    exact h E l u v f (fun s d => Nat.le_trans ha (he s d)) ha ⟨Nat.le_of_not_lt (fol_low f he),he⟩
  · exact fun h _ l _ _ f _ ha d => h l ha _ _ (Fol_Rch f d.2)

theorem extend_eq (D : List Step) (f : T → T) (x : T) :
    D.foldl extend f x = f (plug D x) := by
  induction D generalizing f with
  | nil => rfl
  | cons s D ih => rw [List.foldl_cons,ih]; cases s <;> rfl

theorem leaves_iff (b w u : T) : leaves b w u = true ↔ ∀ D κ,
    Fol D u κ → (∀ s ∈ D, fst w < s.hd) → fst κ ≤ fst w → b < plug D (P (fst w+1) Z Z) → κ ≤ w := by
  simp only [leaves,walk_iff,guard_iff,Bool.or_eq_true,decide_eq_true_eq,extend_eq,id_eq]
  constructor
  · exact fun h D κ f d k b => (h D κ f d k).resolve_right fun ne => ne b
  · intro h D κ f d k
    by_cases t : b < plug D (P (fst w+1) Z Z)
    · exact .inl (h D κ f d k t)
    · exact .inr t

theorem push_eq (E : List Step) : (E.foldl push []).reverse = E := by
  suffices ∀ R, E.foldl push R = E.reverse ++ R by simp [this]
  induction E with
  | nil => intro R; rfl
  | cons s E ih => intro R; simp [ih,push]

theorem jumps_iff (a : Nat) (b : T) : jumps a b = true ↔ ∀ l, a ≤ l → JU l b := by
  simp only [jumps,walk_iff,guard_iff,nodes_iff,lower_iff,Bool.or_eq_true,leaves_iff,decide_eq_true_eq,push_eq]
  constructor
  · intro h l ha w E D u v κ r hw he f hd g hk c lt
    have e : l = fst w := Nat.le_antisymm (Nat.le_of_not_lt fun h => fol_low f he h) hw
    subst l
    obtain ⟨A,hi,p⟩ := Rch_Fol r
    have low : fst w ≤ fst b := by
      cases A with
      | nil => cases p; exact Nat.le_refl _
      | cons s A => exact Nat.le_of_lt ((by cases p <;> rfl : s.hd = fst b) ▸ hi s (.head _))
    have q := h A w p (fun s d => Nat.le_trans (Nat.succ_le_succ ha) (hi s d))
      ⟨ha,Nat.succ_le_succ low,hi⟩ E _ u v f he rfl
    exact (q.resolve_right fun ne => ne c) D κ g hd hk lt
  · rintro h A w p _ ⟨ha,_,hi⟩ E i u v f he rfl
    letI := decCond (fst w) u E
    by_cases c : CondU (fst w) u E
    · exact .inl fun D κ g hd hk lt => h _ ha w E D u v κ (Fol_Rch p hi) (Nat.le_refl _) he f hd g hk c lt
    · exact .inr c

theorem check_eq_true (x : T) : check x = true ↔ Orig.isNF x := by
  induction x with
  | Z => simp [check, Orig.isNF, isAF.z, InvT, JTU]
  | P a b c ib ic =>
    rw [check]
    simp only [Bool.and_eq_true,ib,ic,decide_eq_true_eq,upper_iff,jumps_iff]
    constructor
    · intro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8, h9⟩
      exact ⟨.p _ _ _ h1 h4 h7, ⟨h2, h5, h8⟩, h3, h6, h9⟩
    · intro ⟨h, ⟨h2, h5, h8⟩, h3, h6, h9⟩
      cases h with | p _ _ _ h1 h4 h7 => exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7, h8, h9⟩

end isNF

/-- 元の定義での `isNF.check_iff_isSubOT`。 -/
theorem isNF.check_iff_isSubOT (x : T) : isNF.check x = true ↔ isSubOT x :=
  (isNF.check_eq_true x).trans (isNF_iff_isSubOT x)

/-- 元の判定と新しい判定は同じ値を返す。 -/
theorem isNF.check_eq : isNF.check = SideMushroom.isNF.check :=
  funext fun x => Bool.eq_iff_iff.2 ((check_eq_true x).trans (isNF_iff.trans decide_eq_true_iff.symm))

end

end Orig

#print axioms Orig.df_eq
#print axioms Orig.fund_cofinal
#print axioms Orig.SubOT.wellFounded
#print axioms Orig.SubOT.fundStep_wellFounded
#print axioms Orig.isNF_iff_isSubOT
#print axioms Orig.isNF.check_iff_isSubOT
#print axioms Orig.isNF.check_eq

end SideMushroom
