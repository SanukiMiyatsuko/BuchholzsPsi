import BuchholzsPsi.SideMushroom.WellFounded

/-! 標準形の上での `fund` の性質: 項がもとの項より小さいこと、可算な標準形では項が標準形になり、
もとの項に追いつくこと（`fund_spec`）。標準形の有限の判定 `isNF.check`。 -/

namespace SideMushroom

open T

namespace T

variable {m l a : Nat} {β S c k φ : T → Prop} {V V' : T → T → Prop} {L : (T → T) →
  Prop} {x y κ κ' b b0 X u s w p q : T} {A C E f g h K : T → T}

theorem Fw.btw {k} (h : Fw l L C x κ) : x ≤ k → k ≤ C X →
    ∃ κ', Fw l L C k κ' ∧ κ ≤ κ' ∧ κ' ≤ X ∧ (k < C X → κ' < X) := by
  induction h generalizing k with
  | nil => exact fun h h' => ⟨k, .nil, h, h', id⟩
  | c1 ha hL _ ih =>
    intro h1 h2
    obtain ⟨e1, e2, rfl, h3, h4⟩ := btw1 (le_le (le_P2 (Z_le _)) h1) h2
    exact (ih h3 h4).imp fun _ => .imp (.c1 ha hL) (.imp id (.imp id fun h h' => h (lt_P1' h')))
  | c2 ha _ ih =>
    intro h1 h2
    obtain ⟨e2, rfl, h3, h4⟩ := btw2 h1 h2
    exact (ih h3 h4).imp fun _ => .imp (.c2 ha) (.imp id (.imp id fun h h' => h (by simpa [lt_P, irrefl] using h')))

/-- 中の成分が `s` 未満の `w` を文脈に入れても、上限 `s` の条件は受け継がれる。 -/
theorem Fw.put {s} (hC : Fw l L C x κ) (h3 : w ≤ κ) (hw : w < M m) (h : I m β (· < s) w) (hs : w < s) :
    C w ≤ x ∧ ∀ {k φ}, Dn k → k w → G m β k (fun _ => (· < s)) φ x → G m β k (fun _ => (· < s)) φ (C w) := by
  induction hC with
  | nil => exact ⟨h3, fun _ hk _ => (G_at hw).2 fun _ => ⟨fun _ => hk, h⟩⟩
  | @c1 a C x y _ _ _ _ ih =>
    have ⟨h1, h2⟩ := ih h3
    have hl : P a (C w) Z ≤ P a x y := le_le (le_P1 h1) (le_P2 (Z_le _))
    exact ⟨hl, fun hk hk' g => ⟨fun hi => ⟨h2 hk hk' (g.1 hi).1, trivial⟩, fun e hM =>
      (g.2 e hM).imp (hk _ _ hl) (.imp (h2 (.lt s) hs) fun _ => trivial)⟩⟩
  | c2 _ _ ih =>
    have ⟨h1, h2⟩ := ih h3
    exact ⟨le_P2 h1, fun hk hk' g => ⟨fun hi => (g.1 hi).imp id (h2 hk hk'), fun e hM =>
      (g.2 e hM).imp (hk _ _ (le_P2 h1)) (.imp id (h2 (.lt s) hs))⟩⟩

theorem Fw.ge (h : Fw l L C x κ) (hκ : P l Z Z ≤ κ) : P l Z Z ≤ x := by
  cases h with
  | nil => exact hκ
  | c1 h | c2 h => exact ge_P h

theorem Fw.size_cap (h : Fw l L C x κ) (X : T) : size (C X) ≤ size x + size X := by
  induction h with
  | nil => exact Nat.le_add_left _ _
  | c1 _ _ _ ih | c2 _ _ ih => simp only [size] at *; omega

theorem Fw.size_lt (h : Fw l L C x κ) (hx : κ < x) : size κ < size x := by
  cases h with
  | nil => exact (irrefl _ hx).elim
  | c1 _ _ h | c2 _ h => have := h.size_le; simp only [size]; omega

/-- `x` と同じ文脈 `C` に `s` を入れたものは、`s` の外側の条件を `x` から受け継ぐ。 -/
theorem hole (hm : m < l) (hF : Fw l L C x κ) : ∀ {φ φ'}, Up φ → (∀ Y, φ' Y → φ Y ∨ ∃ r, φ (C r)) →
    G m β c V φ x → G m β c V (fun t => φ' (C t)) s → G m β c V φ' (C s) := by
  induction hF with
  | nil => exact fun _ _ _ => id
  | c1 ha _ _ ih =>
    exact fun hφ h g g' => ⟨fun hi => ⟨ih hφ.P1 (fun _ => h _) (g.1 hi).1 g', trivial⟩, fun e => nn hm (e ▸ ha)⟩
  | c2 ha _ ih =>
    exact fun hφ h g g' => ⟨fun hi => ⟨mono_φ (fun _ h1 h2 => (h _ h2).elim id fun ⟨_, hr⟩ =>
      hφ _ _ (.inl (lt_P1 h1)) hr) (g.1 hi).1, ih hφ.P2 (fun _ => h _) (g.1 hi).2 g'⟩, fun e => nn hm (e ▸ ha)⟩

theorem G_top : G m β c V φ (M m) := ⟨fun _ => ⟨trivial, trivial⟩, (nq (Nat.lt_succ_self _) ·)⟩

/-- 成分 `q` の中を引数へ下りながら、しきい値の条件を `β` から `β'` へ、上限を `S` から `q` へ取り替える。 -/
theorem chain {β' q} (hN : isNF q) (hq : q < M l) (h : H l β S Tt q) (hX : ∀ {x y C κ}, isNF (P l x y) →
    P l x y ≤ q → size x < size q → S (P l x y) → H l β S β x → Fw (l + 1) Tt C x κ → κ < M l → β' (C (M l)) →
    β (C (M l)) ∧ (S κ → κ ≤ q)) : J l β' q :=
  (G_at hq).2 fun _ => ⟨fun _ => trivial, go _ .refl .refl hN hq h trivial (.inr rfl)⟩
where
  go : ∀ n {κ c}, size κ ≤ n → n ≤ size q → isNF κ → κ < M l → H l β S Tt κ → c κ → κ ≤ q →
      G l β' c (fun _ => (· < q)) Tt κ
  | _, Z, _, _, _, _, _, _, _, _ => trivial
  | n + 1, P i x y, _, hs, hn, hN, hκ, h, hk, hq => by
    simp only [size] at hs
    refine ⟨(nn · (P_M.1 hκ)), fun e _ => ?_⟩
    subst i
    have hy := lt_le hN.2.2.1 hq
    have ⟨h1, h2, h3⟩ := h.2 rfl trivial
    refine ⟨hk, G_iff.2 fun C κ' hF hκ' hL => ?_, go n (by omega) (by omega) hN.2.1 (trans hN.2.2.1 hκ) h3 hy
      (.inl hy)⟩
    have ⟨h4, h5⟩ := hX hN hq (by omega) h1 h2 hF hκ' hL
    have h2 := G_iff.1 h2 C κ' hF hκ' h4
    have := hF.size_le
    have h5 : κ' < q := (total κ' (P l x y)).elim (lt_le · hq) fun h =>
      (h5 (((G_at hκ').1 h2 trivial).1 (le_le (ge_P .refl) h))).resolve_right fun e => by subst e; omega
    exact go n (by omega) (by omega) (hF.nf hN.1) hκ' h2 h5 (.inl h5)

/-- `P l x Z ≤ κ` なら、`x ≤ k < b < C (M l)` となる `k` は成分を通っていくらでも小さくなる。 -/
theorem no_desc (hF : Fw (l + 1) Tt C x κ) (hL : b < C (M l)) (hx : P l x Z ≤ κ) :
    ∀ n {k}, size k < n → H l Tt (· < P l b Z) Tt k → x ≤ k → ¬ k < b
| 0, _, h, _, _ => nomatch h
| n + 1, k, hs, h, h1 => fun h2 => by
  obtain ⟨κ', hF', h3, _, h4⟩ := hF.btw h1 (.inl (trans h2 hL))
  have h4 := h4 (trans h2 hL)
  have hs' := hF'.size_le
  have h3 := le_le hx h3
  obtain ⟨k', y, rfl⟩ := idx_eq (le_le (ge_P .refl) h3) h4
  have ⟨h5, h6, _⟩ := (G_iff.1 h _ _ hF' h4 trivial).2 rfl trivial
  exact no_desc hF hL hx n (by simp only [size] at hs'; omega) h6
    ((le_P.1 h3).resolve_left (Nat.lt_irrefl _) |>.2.imp id And.left) (lt_P1' h5)

/-- `b` の添字 `l` の成分がすべて `P l b Z` 未満なら、`J l (b < ·) b` も成り立つ。 -/
theorem J_good (hN : isNF b) (h : H l Tt (· < P l b Z) Tt b) : J l (b < ·) b := G_iff.2 fun C w hF hw _ =>
  chain (hF.nf hN) hw (G_iff.1 h C w hF hw trivial) fun {_ y _ _} _ hq _ hx h1 hF _ hL => ⟨trivial, fun _ =>
    .inl (lt_le ((total _ _).resolve_right (no_desc hF hL · _ .refl h1 (.inr rfl) (lt_P1' hx)))
      (le_le (le_P2 (Z_le y)) hq))⟩

theorem lt_self {c} : ∀ {x}, isNF x → x < P a b c → x < P a b x
| Z, _, _ => trivial
| P _ _ _, h, h' => h'.imp id (.imp id (.imp id fun h' => ⟨h'.1, h.2.2.1⟩))

/-- 引数を `b` から小さい `X` に取り替えた項。`J` のしきい値を、反例に現れる引数へ下げ続けることはできない。 -/
theorem Node (hN : isNF (P a b Z)) (hX : isNF X) (hlt : X < b) (hT : ∀ γ, X ≤ γ → Tf (J a (γ < ·)) X b)
    (hl : ∀ m, a < m → ∀ s, P m X Z ≤ s → Tf (H m Tt (· < s) Tt) X b) : isNF (P a X Z) := by
  refine ⟨hX, trivial, trivial, fun m hm => J_P.1 (Q.c1 (nn · .refl) (fun _ s hs => hl m hm s hs) .j .top _
    (le_P1 (.inl hlt)) (.inr rfl) (J_P.2 (hN.2.2.2.1 m hm))), Decidable.byContradiction fun hn => ?_⟩
  suffices ∀ γ, X ≤ γ → γ ≤ b → ¬ J a (γ < ·) X from
    this b (.inl hlt) (.inr rfl) (hT b (.inl hlt) b (.inl hlt) (.inr rfl) hN.2.2.2.2)
  intro γ
  induction γ using nf_wf.induction with
  | h _ ih =>
    refine fun hl hle hJ => hn (G_iff.2 fun C w hF hw _ => chain (hF.nf hX) hw (J_leaf hJ hF hw)
      fun {x _ C' κ} hN _ _ _ _ hF hκ hL => ⟨(total _ _).resolve_right fun h => ?_, id⟩)
    have h1 := lt_le (hF.lt hκ) h
    have h2 : J a (x < ·) (C' (M a)) := hole .refl hF .top (fun _ => .inl) hN.2.2.2.2 G_top
    obtain hx | hx := total x X
    · exact hn (hT _ (.inr rfl) _ (.inl hL) (le_le h hle) (mono_β (fun _ => trans hx) h2))
    · exact ih x ⟨hN.1, h1⟩ hx (.inl (lt_le h1 hle)) (hT x hx _ (.inl hL) (le_le h hle) h2)

theorem hi {l'} (hC : Fw l' L C p q) (h : s < M l) (ha : l ≤ a) (m) (hm : a < m) (r) (_ : P m (C s) Z ≤ r) :
    Tf (H m Tt (· < r) Tt) (C s) (C u) :=
  Q.cx hC .top (.triv (lt_le h (ge_P (Nat.lt_of_le_of_lt ha hm)))) (.s r) .top

/-- 文脈の穴を標準形のまま小さくする。 -/
theorem NFcx (hC : Fw l L C p q) (hN : isNF (C u)) (hs : isNF s) (h : s < u) (hl : s < M l)
    (H : ∀ {C}, Cx l L C → L C → ∀ γ, C s ≤ γ → Q l (γ < ·) s u) : isNF (C s) := by
  induction hC with
  | nil => exact hs
  | @c1 a C _ _ _ ha hL hC ih =>
    refine Node hN (ih hN.1) (hC.at.mono h) (fun γ hγ => Q.cx hC (.gt _) ?_ .j .top) (hi hC hl ha)
    obtain h2 | rfl := Nat.lt_or_eq_of_le ha
    · exact .triv (lt_le hl (ge_P h2))
    · exact H hC.at (hL rfl) γ hγ
  | c2 _ hC ih => exact ⟨hN.1, ih hN.2.1, lt_self (ih hN.2.1) (trans (hC.at.mono h) hN.2.2.1), hN.2.2.2⟩

/-- `P l (h (M l)) Z` が `dom` になるための、添字 `l` の節の条件。 -/
abbrev Lm (l : Nat) (h : T → T) : (T → T) → Prop := fun C => h (M l) ≤ C (P l (h (M l)) Z)

theorem Cx.tf (hC : Cx l L C) (hm : m < l) (hφ : Up φ) (g : G m β c V (fun t => φ (C t)) s) :
    Tf (G m β c V φ) (C s) (C X) :=
  fun _ h1 h2 g' => have ⟨_, h, _⟩ := (hC _).btw h1 h2; hole hm h hφ (fun _ => .inl) g' g

theorem NFom (hh : Cx (l + 1) Tt h) (hg : Cx l (Lm l h) g) (hN : isNF (g (P l (h (M l)) Z)))
    (hw : w < M l) (hs : isNF (P l (h w) Z)) : isNF (g (P l (h w) Z)) := by
  refine NFcx (hg Z) hN hs (lt_P1 (hh.mono hw)) (.inl .refl) fun hC h1 _ h2 => .c1 (nn · .refl) fun _ _ _ =>
    hh.tf .refl (.gt _) ((G_at hw).2 fun h => False.elim ?_)
  have ⟨κ, h3, h4, h5, _⟩ := (hC _).btw (.inl (le_lt h2 h)) h1
  obtain ⟨e1, e2, rfl, h6, h7⟩ := btw1 h4 h5
  have ⟨ε, h8, _⟩ := (hh _).btw h6 h7
  have := h8.size_cap (M l)
  have := h3.size_lt (lt_le (.inl .refl : P l e1 e2 < M l) ((hh _).ge (.inr rfl)))
  simp only [size] at *; omega

theorem NFmah (hh : Cx (l + 1) Tt h) (hN : isNF (h (M l))) (hs : isNF s) (h1 : s < M l) : isNF (h s) :=
  NFcx (hh Z) hN hs h1 (trans h1 (.inl .refl)) fun _ _ _ _ => .triv h1

theorem NFin (hh : Cx (l + 1) Tt h) (hN : isNF (P l (h (M l)) Z)) (hs : isNF s) (h1 : s < M l)
    (hJ : J l (h s < ·) s) : isNF (P l (h s) Z) :=
  Node hN (NFmah hh hN.1 hs h1) (hh.mono h1) (fun _ hγ => hh.tf .refl .top (mono_β (fun _ => le_lt hγ) hJ))
    (hi (hh Z) h1 .refl)

/-- 基本列の項 `x'` と元の項 `x` の関係。 -/
structure R (x' x : T) : Prop where
  nf : isNF x'
  lt : x' < x
  q : ∀ {m β} [DecidablePred β], Up β → Q m β x' x

theorem R.c1 (hN : isNF (P a b Z)) (hX : isNF X) (lt : X < b)
    (q : ∀ {m β} [DecidablePred β], m ≤ a → Up β → Q m β X b)
    (hl : ∀ m, a < m → ∀ s, P m X Z ≤ s → Tf (H m Tt (· < s) Tt) X b) : R (P a X Z) (P a b Z) where
  nf := Node hN hX lt (fun _ _ => q .refl (.gt _) .j .top) hl
  lt := lt_P1 lt
  q hβ := .c1 (fun hm => q (Nat.le_of_lt hm) hβ) fun e s _ => q (Nat.le_of_eq e.symm) hβ (.s s) hβ

theorem R.c0 (hN : isNF (P a b Z)) (h : R X b) : R (P a X Z) (P a b Z) :=
  .c1 hN h.nf h.lt (fun _ => h.q) fun _ _ s _ => h.q .top (.s s) .top

theorem R.c2 {c c'} (hN : isNF (P a b c)) (h : R c' c) : R (P a b c') (P a b c) where
  nf := ⟨hN.1, h.nf, lt_self h.nf (trans h.lt hN.2.2.1), hN.2.2.2⟩
  lt := lt_P2 h.lt
  q hβ := .cx (.c2 (L := Tt) (κ := Z) .refl .nil) hβ (h.q hβ)

theorem iter_ind {F : T → T} {p q : T → Prop} (h0 : p x ∧ q x) (h : ∀ w, p w → p (F w) ∧ q (F w)) :
    ∀ t, p (iter F x t) ∧ q (iter F x t)
| Z => h0
| P _ _ t => h _ (iter_ind h0 h t).1

/-- 反復の項 `w` が、レベル `m` の条件を `K` に沿う項 `e` から受け継ぐこと。 -/
def It (m : Nat) (K : T → T) (w : T) : Prop := ∀ (l) {L β c S φ e κ}, m < l → Fw l L K e κ → Up φ →
  G m β c S φ e → G m β c S (fun _ => ∃ r, φ (K r)) w

theorem It.z : It m K Z := by unfold It; intros; exact trivial

theorem It.next (h : It m K w) : It m K (K w) := fun l _ _ _ _ _ _ _ hm hF hφ g =>
  hole hm hF hφ (fun _ => .inr) g (h l hm hF hφ g)

theorem It.put {e} (h : It m K w) (hm : m < l) (hF : Fw l L K e κ) (hφ : Up φ)
    (g : G m β c V φ e) : G m β c V φ (K w) :=
  hole hm hF hφ (fun _ => .inl) g (mono_φ (fun _ _ => (⟨_, ·⟩)) (h l hm hF hφ g))

theorem It.tr (h : It m K w) (hK : Cx l L K) (hm : m < l) : Q m β (K w) (K X) :=
  fun _ _ _ _ hφ _ h1 h2 => have ⟨_, h4, _⟩ := (hK _).btw h1 h2; h.put hm h4 hφ

theorem Cx.in (hC : Cx l (Lm l h) C) (hh : Cx (l + 1) Tt h) : Cx l (fun C => h (M l) ≤ C (M l)) fun t =>
    C (P l (h t) Z) :=
  fun X => (hC _).join (fun _ => id) (.c1 .refl (fun _ => .inr rfl) (hh X).low)

/-- `dom` が `Om` になる文脈の条件。 -/
def Omc (l : Nat) (h A E : T → T) : Prop := (Cx l (Lm l h) fun t => A (E t)) ∧ Cx (l + 1) Tt A ∧ Cx l (Lm l h) E ∧
  (∀ Y, E (P l Y Z) < M l) ∧ Cx (l + 1) Tt h

theorem S4 (H : Omc l h A E) (hN : isNF (P l (A (E (P l (h (M l)) Z))) Z)) (hlt : A (E (P l (h (M l)) Z)) < h (M l)) :
    ∀ t, R (P l (A (iter (fun w => E (P l (h w) Z)) (E (P l (h Z) Z)) t)) Z) (P l (A (E (P l (h (M l)) Z))) Z) := by
  have ⟨hg, hA, hE, hM, hh⟩ := H
  let F w := E (P l (h w) Z)
  have hF := hE.in hh
  have hNL : isNF (P l (h (M l)) Z) := (hg _).nf hN.1
  have hZ w : P l Z Z ≤ F w := (hE _).ge (ge_P .refl)
  let p w := isNF (P l (h w) Z) ∧ w < M l ∧ w < F w ∧ (∀ m, m < l → It m F w) ∧
    ∀ β, Up β → ∀ s, w ≤ s → Tf (I l β (· < s)) w (F (M l))
  suffices H : ∀ w, p w → p (F w) ∧ R (P l (A (F w)) Z) (P l (A (F (M l))) Z) from fun t =>
    (iter_ind (q := fun w => R (P l (A w) Z) _) (H Z ⟨NFin hh hNL (s := Z) trivial trivial trivial, trivial,
      Z_lt (hZ Z), fun _ _ => .z, fun _ _ _ _ _ _ _ _ => trivial⟩) H t).2
  intro w ⟨h1, hw, h3, h4, h5⟩
  have hb := hg.mono (lt_P1 (a := l) (c := Z) (c' := Z) (hh.mono hw))
  have hT β (hβ : Up β) s (hs : F w ≤ s) : Tf (I l β (· < s)) (F w) (F (M l)) := fun e h1 h2 g =>
    have h' := lt_le h3 hs
    have ⟨_, h6, h7, _⟩ := (hF _).btw h1 h2
    (h6.put h7 hw (h5 β hβ s (.inl h') e (le_le (.inl h3) h1) h2 g) h').2 .top trivial g
  have hR := R.c1 hN (NFom hh hg hN.1 hw h1) hb (fun hm hβ => .cx (hA Z) hβ (by
    obtain hm | rfl := Nat.lt_or_eq_of_le hm
    · exact (h4 _ hm).tr hF hm
    · exact .top (hM _) (hT _ hβ))) (hi (hg Z) (s := P l (h w) Z) (.inl .refl) .refl)
  have hX := (hA _).nf hR.nf.1
  refine ⟨⟨NFin hh hNL hX (hM _) (chain (β := (A (F w) < ·)) hX (hM _) (J_leaf hR.nf.2.2.2.2 (hA _) (hM _))
    fun _ _ hs _ h1 hF _ hL => ⟨(total _ _).resolve_right fun h2 => ?_, id⟩), hM _, hF.mono h3, (h4 · · |>.next),
      hT⟩, hR⟩
  have hb := trans hb hlt
  have h2 := le_lt h2 hb
  have ⟨κ, h3, h4, _, h5⟩ := (hh _).btw (.inl hL) (.inl h2)
  have h5 := h5 h2
  have g := G_iff.1 (hole .refl hF (.gt _) (fun _ => .inl) h1 G_top) _ _ h3 h5 hb
  refine (((G_at h5).1 g trivial).1 (le_le (hZ w) h4)).elim (absurd_le · h4) fun e => ?_
  subst e
  have := h3.size_lt (lt_le h5 ((hF.at _).ge (.inr rfl)))
  have := hF.size_cap (M l)
  simp only [size] at *; omega

theorem S2 (hN : isNF (P a b Z)) (h : R b0 b) : ∀ t, R (iter (P a b0) (P a b0 Z) t) (P a b Z) := by
  have h0 := R.c0 hN h
  let p y := isNF y ∧ y < P a b0 y ∧ (∀ m, m < a → It m (P a b0) y) ∧
    ∀ {β s}, y < s → H a β (· < s) β b0 → H a β (· < s) Tt y
  suffices H : ∀ y, p y → p (P a b0 y) ∧ R (P a b0 y) (P a b Z) from fun t =>
    (iter_ind (q := (R · _)) (H Z ⟨trivial, trivial, fun _ _ => .z, fun _ _ => trivial⟩) H t).2
  intro y ⟨h1, h2, h3, h4⟩
  have h1' : isNF (P a b0 y) := ⟨h0.nf.1, h1, h2, h0.nf.2.2.2⟩
  refine ⟨⟨h1', lt_P2 h2, (h3 · · |>.next), fun h hb =>
      ⟨(nn · .refl), fun _ _ => ⟨h, hb, h4 (trans h2 h) hb⟩⟩⟩, h1', lt_P1 h.lt, fun {m _} _ hβ => ?_⟩
  obtain hm | rfl | hm := Nat.lt_trichotomy m a
  · exact fun _ _ k _ hφ e h5 h6 g =>
      (h3 m hm).put (L := Tt) hm (.c2 .refl .nil) hφ (h0.q hβ k hφ e (le_le (le_P2 (Z_le y)) h5) h6 g)
  · refine .top (P_M.2 .refl) fun s hs e h5 h6 g => ?_
    obtain ⟨e1, e2, rfl, h7, h8⟩ := btw1 h5 h6
    have hb := h.q hβ (.s s) hβ e1 h7 h8 (g.2 rfl trivial).2.1
    exact ⟨(nn · .refl), fun _ _ => ⟨trivial, hb, h4 (lt_le h2 hs) hb⟩⟩
  · exact .triv (.inl hm)

/-- `F` の反復は `F (M l)` 未満の `k` に追いつく。 -/
theorem cof3 {F s k} (hF : Cx l L F) (hL : ∀ C, L C → β (C (M l))) (hβ : Up β) (hM : F (M l) < M l)
    (hs : P l Z Z ≤ s) (hk : k < F (M l)) (hG : H l β (· ≤ k) Tt k) : ∃ t, k < iter F s t :=
  go _ .refl (.inr rfl) hG
where
  go : ∀ n {x}, size x < n → x ≤ k → H l β (· ≤ k) Tt x → ∃ t, x < iter F s t
  | 0, _, h, _, _ => nomatch h
  | n + 1, x, hn, hx, hG => by
    have hk := le_lt hx hk
    obtain h1 | h1 := total x (F Z)
    · exact ⟨P 0 Z Z, trans h1 (hF.mono (Z_lt hs))⟩
    have ⟨κ, h2, _, _, h3⟩ := (hF _).btw h1 (.inl hk)
    have h4 := h2.path hβ hL (h3 hk) .top trivial hG
    have h5 : size κ < size x := by
      cases h2 with
      | nil => exact (irrefl _ hM).elim
      | c1 _ _ h | c2 _ h => have := h.size_le; simp only [size]; omega
    suffices ∃ t, κ < iter F s t from this.elim fun t ht => ⟨P 0 Z t, h2.lt ht⟩
    exact (total κ (P l Z Z)).elim (⟨Z, lt_le · hs⟩) fun h => go n (by omega) (((G_at (h3 hk)).1 h4 trivial).1 h) h4

theorem cof1 (h : ∀ y1 y2, isNF (P a y1 y2) → y1 < b → ∃ t, y1 < f t) : ∀ y, isNF y → y < P a b Z → ∃ t,
    y < P a (f t) Z
| Z, _, _ => ⟨Z, trivial⟩
| P i y1 y2, hy, hl => by
  obtain h1 | ⟨rfl, h1⟩ := lt_P.1 hl
  · exact ⟨Z, .inl h1⟩
  · exact (h y1 y2 hy (lt_P1' hl)).imp fun _ => lt_P1

theorem cof2 (h : ∀ y, isNF y → y < b → y ≤ b0) : ∀ y, isNF y → y < P a b Z → ∃ t, y < iter (P a b0) (P a b0 Z) t
| Z, _, _ => ⟨Z, trivial⟩
| P i y1 y2, hy, hl => by
  obtain h1 | ⟨h0, -⟩ := lt_P.1 hl
  · exact ⟨Z, .inl h1⟩
  subst i
  obtain h1 | h1 := h _ hy.1 (lt_P1' hl)
  · exact ⟨Z, lt_P1 h1⟩
  · subst y1
    have ⟨t, ht⟩ := cof2 h _ hy.2.1 (trans hy.2.2.1 hl)
    exact ⟨P 0 Z t, lt_P2 ht⟩

theorem lt_c2 {c : T} : ∀ {y}, y < P a b c → (∀ c', y < P a b c') ∨ ∃ y2, y = P a b y2 ∧ y2 < c
| Z, _ => .inl fun _ => trivial
| P i y1 y2, h => by
  obtain h | ⟨rfl, h | ⟨rfl, h⟩⟩ := h
  · exact .inl fun _ => .inl h
  · exact .inl fun _ => lt_P1 h
  · exact .inr ⟨_, rfl, h⟩

/-- `df x` の意味。`one`・`om` では、項が標準形で `x` に追いつく。`Mah`・`Om` では、関数が文脈になる。 -/
def Good (x : T) : D → Prop
| .zero => x = Z
| .one x0 => R x0 x ∧ ∀ y, isNF y → y < x → y ≤ x0
| .om f => (∀ t, R (f t) x) ∧ ∀ y, isNF y → y < x → ∃ t, y < f t
| .Mah l f => Cx (l + 1) Tt f ∧ x = f (M l)
| .Om l h A E => Omc l h A E ∧ x = A (E (P l (h (M l)) Z))

theorem Good.map (hx : Good x (.Om l h A E)) (hM : ∀ t, g t < M a) (h1 : Cx l (Lm l h) fun t => g (A (E t)))
    (h2 : a ≠ l → Cx (l + 1) Tt fun t => g (A t)) : Good (g x) ((D.Om l h A E).map a g) := by
  obtain ⟨⟨_, _, h3, h4, h5⟩, rfl⟩ := hx
  dsimp only [D.map]
  split
  · subst a; exact ⟨⟨h1, fun _ => .nil, h1, fun _ => hM _, h5⟩, rfl⟩
  · exact ⟨⟨h1, h2 ‹_›, h3, h4, h5⟩, rfl⟩

/-- `P a b Z` で `b = K (M l)`、`a < l` の場合の基本列。 -/
theorem S3 (hN : isNF (P a (K (M l)) Z)) (ha : a < l) (hK : Cx l L K)
    (hK' : ∀ w, isNF w → w < M l → J l Tt w → isNF (K w)) : Good (P a (K (M l)) Z) (.it a l K) := by
  refine ⟨?_, cof1 fun y1 y2 hy h => ?_⟩
  · let p w := isNF w ∧ w < M l ∧ J l Tt w ∧ w < P l (K w) Z ∧ ∀ m, m < l → It m K w
    have H w : p w → R (P a (K w) Z) (P a (K (M l)) Z) := fun ⟨h1, h2, h3, h4, h5⟩ =>
      .c1 hN (hK' w h1 h2 h3) (hK.mono h2) (fun h _ => have h := Nat.lt_of_le_of_lt h ha; (h5 _ h).tr hK h)
        fun m _ s hs => by
        obtain hm | rfl | hm := Nat.lt_trichotomy m l
        · exact (h5 m hm).tr hK hm (.s s) .top
        · exact have h := lt_le h4 hs; fun _ h5 h6 => have ⟨_, hF, h6, _⟩ := (hK _).btw h5 h6
            (hF.put h6 h2 (mono_S (fun _ _ => (trans · h)) ((G_at h2).1 h3 trivial).2) h).2 (.lt s) h
        · exact hi (hK Z) h2 .refl m hm s hs
    refine fun t => H _ (iter_ind (p := p) (q := Tt) ⟨?_, trivial⟩ (fun w hw => ⟨?_, trivial⟩) t).1
    · exact ⟨⟨trivial, trivial, trivial, fun _ _ => trivial, trivial⟩, .inl .refl, J_P.2 trivial,
        lt_P1 (Z_lt ((hK _).ge (.inr rfl))), fun m hm _ _ _ _ _ _ _ _ _ _ _ _ =>
          ⟨fun _ => ⟨trivial, trivial⟩, (nq hm ·)⟩⟩
    · have h1 := (H w hw).nf
      have ⟨_, h2, _, h4, h5⟩ := hw
      exact ⟨⟨h1.1, trivial, trivial, fun m hm => h1.2.2.2.1 m (Nat.lt_trans ha hm), J_good h1.1 (h1.2.2.2.1 l ha)⟩,
        .inl .refl, J_P.2 (h1.2.2.2.1 l ha), lt_P1 (hK.mono h4), fun m hm _ _ _ _ _ _ _ _ hm' hF hφ g =>
          ⟨fun _ => ⟨(h5 m hm).next _ hm' hF hφ g, trivial⟩, (nq hm ·)⟩⟩
  · have ⟨t, ht⟩ := cof3 (F := fun w => P l (K w) Z) (L := Tt) (β := Tt)
      (fun X => .c1 .refl (fun _ => trivial) ((hK X).join (E := id) (fun _ _ => trivial) .nil)) (fun _ => id) .top
      (.inl .refl) (.inr rfl) (lt_P1 h) (J_leaf (J_P.2 (hy.2.2.2.1 l ha)) .nil (.inl .refl))
    exact match t, ht with
    | Z, h => (not_lt_Z _ (lt_P1' h)).elim
    | P _ _ t, h => ⟨t, lt_P1' h⟩

theorem good : ∀ {x}, isNF x → Good x (df x)
| Z, _ => rfl
| P a b Z, hN => by
  have ih := good hN.1
  unfold df
  revert ih
  cases df b with
  | zero =>
    rintro rfl
    cases a with
    | zero =>
      exact ⟨⟨trivial, trivial, fun _ => .triv trivial⟩, fun
        | Z, _, _ => .inr rfl
        | P _ _ _, _, h => nomatch idx_lt h⟩
    | succ l => exact ⟨fun _ => .nil, rfl⟩
  | one x0 => exact fun ih => ⟨S2 hN ih.1, cof2 ih.2⟩
  | om f => exact fun ih => ⟨fun t => .c0 hN (ih.1 t), cof1 fun _ _ hy => ih.2 _ hy.1⟩
  | Mah l f =>
    rintro ⟨hf, rfl⟩
    dsimp only
    split
    · exact S3 (L := Tt) hN ‹_› (fun X => (hf X).low) fun _ hs hw _ => NFmah hf hN.1 hs hw
    split
    · subst a; exact ⟨⟨fun _ => .nil, fun _ => .nil, fun _ => .nil, fun _ => .inl .refl, hf⟩, rfl⟩
    · exact ⟨fun X => .c1 (by omega) (fun _ => trivial) (hf X), rfl⟩
  | Om l h A E =>
    intro hx
    have ⟨⟨hg, hA, hE, hM, hh⟩, h1⟩ := hx
    subst h1
    dsimp only
    split
    · exact S3 hN ‹_› (hg.in hh) fun w hs hw hJ => NFom hh hg hN.1 hw (NFin hh ((hg _).nf hN.1) hs hw
        (mono_β (fun _ _ => trivial) hJ))
    split
    · obtain ⟨rfl, hlt⟩ := ‹_›
      refine ⟨S4 hx.1 hN hlt, cof1 fun y1 y2 hy h2 => ?_⟩
      obtain h3 | h3 := total y1 (A Z)
      · exact ⟨Z, trans h3 (hA.mono (Z_lt ((hE _).ge (ge_P .refl))))⟩
      have ⟨κ, h4, _, _, h6⟩ := (hA _).btw h3 (.inl h2)
      have h6 := h6 h2
      exact (cof3 (hE.in hh) (fun _ => lt_le (trans h2 hlt)) (.gt _) (hM _) ((hE _).ge (ge_P .refl)) h6
        (J_leaf hy.2.2.2.2 h4 (trans h6 (hM _)))).imp fun _ => h4.lt
    · have h0 : l ≤ a := Nat.le_of_not_lt ‹_›
      have hL e := (total _ _).resolve_left (‹¬ (_ ∧ _)› ⟨e, ·⟩)
      exact hx.map (g := (P a · Z)) (fun _ => .inl .refl) (fun X => .c1 h0 hL (hg X))
        fun h X => .c1 (Nat.lt_of_le_of_ne h0 (Ne.symm h)) (fun _ => trivial) (hA X)
| P a b (P i x y), hN => by
  have hl {l κ} {f : T → T} {L} (h : Cx l L f) (e : P i x y = f κ) (hκ : P l Z Z ≤ κ) : l ≤ a :=
    Nat.le_trans (idx_le (e ▸ (h _).ge hκ)) (idx_le (.inl hN.2.2.1))
  have ih := good hN.2.1
  unfold df
  revert ih
  cases df (P i x y) with
  | zero => exact nofun
  | one f => exact fun ih => ⟨.c2 hN ih.1, fun y hy h => (lt_c2 h).elim (.inl <| · _) fun ⟨_, e, h'⟩ => by
      subst e; exact le_P2 (ih.2 _ hy.2.1 h')⟩
  | om f => exact fun ih => ⟨fun t => .c2 hN (ih.1 t), fun y hy h => (lt_c2 h).elim (⟨Z, · _⟩) fun ⟨_, e, h'⟩ => by
      subst e; exact (ih.2 _ hy.2.1 h').imp fun _ => lt_P2⟩
  | Mah l f => exact fun ⟨hf, hb⟩ => ⟨fun X => .c2 (hl hf hb (.inr rfl)) (hf X), congrArg (P a b) hb⟩
  | Om l h A E =>
    intro hx
    have h0 := hl hx.1.1 hx.2 (ge_P .refl)
    exact hx.map (g := P a b) (fun _ => .inl .refl) (fun X => .c2 h0 (hx.1.1 X))
      fun h X => .c2 (Nat.lt_of_le_of_ne h0 (Ne.symm h)) (hx.1.2.1 X)

theorem Fw.big {h C p q} (hC : Fw l (Lm l h) C p q) (h1 : M l ≤ h (M l)) (hN : isNF (C (P l (h (M l)) Z))) :
    ¬ C (P l (h (M l)) Z) < P 0 (M 0) Z := by
  have h0 {a b c} (h : P a b c < P 0 (M 0) Z) : a = 0 := (h.resolve_left (Nat.not_lt_zero _)).1
  induction hC with intro h <;> cases h0 h
  | nil => exact absurd_le (lt_P1' h) h1
  | c1 ha hLa =>
    cases Nat.le_zero.1 ha
    exact absurd_le (lt_P1' h) (le_le h1 (hLa rfl))
  | c2 _ _ ih => exact ih hN.2.1 (trans hN.2.2.1 h)

/-- 基本列の項はもとの項より小さい。可算な標準形の `dom` は `Mah`・`Om` にならず、項は標準形で、もとの項に追いつく。 -/
theorem fund_spec (hs : isNF s) : (∀ t, Dm s t → fund s t < s) ∧ (s < P 0 (M 0) Z →
    (∀ t, isNF (fund s t) ∧ fund s t ≤ s) ∧ ∀ x, isNF x → x < s → ∃ t, Dm s t ∧ x ≤ fund s t) := by
  have hg := good hs
  unfold fund Dm
  revert hg
  cases df s with
  | zero => rintro rfl; exact ⟨nofun, fun _ => ⟨fun _ => ⟨trivial, .inr rfl⟩, fun _ _ h => (not_lt_Z _ h).elim⟩⟩
  | one => exact fun ⟨h, h'⟩ => ⟨fun _ _ => h.lt, fun _ => ⟨fun _ => ⟨h.nf, .inl h.lt⟩, fun x hx hl =>
      ⟨Z, trivial, h' x hx hl⟩⟩⟩
  | om => exact fun ⟨h, h'⟩ => ⟨fun t _ => (h t).lt, fun _ => ⟨fun t => ⟨(h t).nf, .inl (h t).lt⟩, fun x hx hl =>
      (h' x hx hl).imp fun _ h => ⟨trivial, .inl h⟩⟩⟩
  | Mah l => exact fun ⟨hf, e⟩ => ⟨fun _ h => e ▸ hf.mono h, fun h => absurd_le h (e ▸ le_le (t := M l)
      (.inl (.inl l.succ_pos)) ((hf _).ge (.inr rfl)))⟩
  | Om =>
    rintro ⟨⟨hg, _, _, _, hh⟩, rfl⟩
    exact ⟨fun _ h => hg.mono h, fun h => ((hg Z).big ((hh _).ge (.inr rfl)) hs h).elim⟩

end T

instance decNF : ∀ x, Decidable (isNF x)
| Z => .isTrue trivial
| P a b c =>
  have := decNF b; have := decNF c
  have : Decidable (∀ l, a < l → H l Tt (· < P l b Z) Tt b) := decidable_of_iff (∀ l, l < top b → a < l → _)
    ⟨fun h l hl => (Nat.lt_or_ge l (top b)).elim (h l · hl) (triv <| top_lt ·), fun h l _ => h l⟩
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- 基本列を計算しない、標準形の有限の判定。 -/
def isNF.check (x : T) : Bool := decide (isNF x)

#print axioms T.fund_spec

end SideMushroom
