import BuchholzsPsi.ExtendedBuchholz.WellFounded

/-! 標準形の上での `fund` の性質: 標準形で閉じること、共終性、バッハマン性、`<` と `fundStep` の推移閉包の
同値、正規関数であること。

標準形で閉じること（`isNF_fund`）は、W. Buchholz, A new system of proof-theoretic ordinal functions (1986) の
Lemma 3.3〜3.6 の考え方を、添字も項の場合に広げたもの。`K` が ◁_z に、`B_self` が Lemma 3.4 にあたる。 -/

namespace ExtendedBuchholz

open T

namespace T

/-- `x ≤ b` で、`x ≠ b` なら `fund b u` も `x` を下回らない。`dom b = .Om l` では `P l Z Z ≤ u` とする。 -/
def LB (x b : T) : Prop :=
  x ≤ b ∧ ∀ u, (∀ l, dom b = .Om l → P l Z Z ≤ u) → x = b ∨ x ≤ fund b u

/-- `b` は列 `g` に追い越され、追い越されるまでの `g t` はどれも `LB (g t) b`。 -/
def Bach (g : T → T) (b : T) : Prop := (∃ t, b < g t) ∧ ∀ t, b < g t ∨ LB (g t) b

/-- `c' ≤ e ≤ c` のとき、`G u c'` の元は `G u e` の元で抑えられる。 -/
def K (c' c u y : T) : Prop := ∀ e, c' ≤ e → e ≤ c → B u (· < y) e → B u (· < y) c'

theorem _root_.ExtendedBuchholz.T_lt_total (s t : T) : s < t ∨ s = t ∨ t < s :=
  (total s t).imp_right fun h => h.symm.imp_left .symm

theorem le_P {a b c a' b' c' : T} :
    P a b c ≤ P a' b' c' ↔ a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ c ≤ c') := by
  simp only [LE.le, lt_P, T.P.injEq, or_assoc, ← and_or_left]

theorem le_P0 {x a b c : T} (h : x ≤ a) : P x Z Z ≤ P a b c :=
  le_P.2 (h.imp_right (⟨·, (Z_le b).imp_right (⟨·, Z_le c⟩)⟩))

theorem le_P1 {a x b c : T} (h : x ≤ b) : P a x Z ≤ P a b c :=
  le_P.2 (.inr ⟨rfl, h.imp_right (⟨·, Z_le c⟩)⟩)

theorem le_P2 {a b x c : T} (h : x ≤ c) : P a b x ≤ P a b c := h.imp lt_P2 (congrArg _)

theorem lt_P_Z {x a b c : T} : P a b c < P x Z Z ↔ a < x := by simp [lt_P, not_lt_Z]

theorem df_ne_zero (a b c : T) : (df (P a b c)).1 ≠ .zero := fun e => by
  have ⟨_, _, _, h, _⟩ := sh (P a b c) nofun
  cases (show dom (P a b c) = _ from e) ▸ h

theorem LB_Z (b : T) : LB Z b := ⟨Z_le b, fun _ _ => .inr (Z_le _)⟩

theorem LB_P1 {a x b c : T} (h : LB x b) : LB (P a x Z) (P a b c) := by
  refine ⟨le_P1 h.1, ?_⟩
  cases c with
  | P => exact fun _ _ => .inr (le_P1 h.1)
  | Z => cases b with
    | Z => exact fun _ _ => .inl (congrArg (P a · Z) (h.1.resolve_left (not_lt_Z x)))
    | P b0 b1 b2 =>
      have h0 := df_ne_zero b0 b1 b2
      have h := h.2
      simp only [dom, fund, df] at h ⊢
      generalize df (P b0 b1 b2) = p at *
      obtain ⟨_ | _ | _ | l, f⟩ := p
      · exact absurd rfl h0
      · exact fun u _ => (h Z nofun).imp (congrArg (P a · Z)) fun h => by cases u <;> exact le_P1 h
      · exact fun u _ => (h u nofun).imp (congrArg (P a · Z)) le_P1
      · by_cases k : l < a <;> simp only [k, ite_true, ite_false]
        · exact fun u hu => (h u hu).imp (congrArg (P a · Z)) le_P1
        · exact fun u _ => by
            cases u <;> exact (h _ fun | _, rfl => le_P1 (Z_le _)).imp (congrArg (P a · Z)) le_P1

theorem LB_P0 {x a : T} (h : LB x a) : ∀ {b c : T}, LB (P x Z Z) (P a b c)
| P _ _ _, _ | Z, P _ _ _ => ⟨le_P0 h.1, fun u hu =>
  .inr (((LB_P1 (LB_Z _)).2 u hu).elim nofun (le_le (le_P0 h.1)))⟩
| Z, Z => by
  refine ⟨le_P0 h.1, ?_⟩
  cases a with
  | Z => exact fun _ _ => .inl (congrArg (P · Z Z) (h.1.resolve_left (not_lt_Z x)))
  | P a0 a1 a2 =>
    have h0 := df_ne_zero a0 a1 a2
    have h := h.2
    simp only [dom, fund, df] at h ⊢
    generalize df (P a0 a1 a2) = p at *
    obtain ⟨_ | _ | _ | l, f⟩ := p
    · exact absurd rfl h0
    · exact fun u hu => (h Z nofun).imp (congrArg (P · Z Z)) fun h => le_le (le_P0 h) (hu _ rfl)
    all_goals exact fun u hu => (h u hu).imp (congrArg (P · Z Z)) le_P0

theorem LB_P2 {a b x c : T} (h : LB x c) : LB (P a b x) (P a b c) := by
  refine ⟨le_P2 h.1, fun u hu => ?_⟩
  cases c with
  | Z => exact .inl (congrArg _ (h.1.resolve_left (not_lt_Z x)))
  | P => exact (h.2 u hu).imp (congrArg _) le_P2

theorem sh_Om {m a : T} (hd : dom a = .Om m) : ∃ k, Fr .one k ∧ k Z = m ∧ Fr (.Om m) (fund a) ∧
    a = fund a (P (k (P Z Z Z)) Z Z) := by
  obtain ⟨c, g, h, h1, h2, h3, h4⟩ := sh a (by rintro rfl; cases hd)
  rw [hd] at h1 h2
  cases h1
  rw [h4]
  exact ⟨_, ‹_›, rfl, h2, h3⟩

theorem _root_.ExtendedBuchholz.fund_mono {m a x y : T} (hd : dom a = .Om m) (h : x < y) : fund a x < fund a y :=
  have ⟨_, _, _, hf, _⟩ := sh_Om hd
  hf.mono h

theorem iter_lt {F : T → T} (h0 : Z < F Z) (h : ∀ {x y}, x < y → F x < F y) (u v : T) :
    ∀ t, iter F t < iter F (P u v t)
| Z => h h0
| P _ _ t => h (iter_lt h0 h _ _ t)

theorem _root_.ExtendedBuchholz.fund_om_lt (u v t : T) {a : T} (ha : dom a = .om) :
    fund a t < fund a (P u v t) := by
  obtain ⟨c, g, h, h1, h2, h3, h4⟩ := sh a (by rintro rfl; cases ha)
  rw [ha] at h1 h2
  rw [h4]
  refine h2.mono ?_
  cases h1 with
  | @succ a k => exact iter_lt (F := P a (k Z)) trivial lt_P2 u v t
  | @lim _ k h _ hf =>
    exact lt_P1 (iter_lt (F := fun x => h (P (k Z) x Z))
      (le_lt (Z_le (h Z)) (hf.mono trivial)) (fun h => hf.mono (lt_P1 h)) u v t)

theorem B_of_lt {u : T} {S : T → Prop} : ∀ {t : T}, isNF t → t < u → B u S t
| Z, _, _ => trivial
| P a b c, h, h' => ⟨B_of_lt h.2.2.1 (trans h.2.2.2.2 h'),
  fun k => absurd_le (trans (s0_lt a b c) h') k⟩

/-- 標準形 `x` と、枠 `h` に入れた項の比較は、`x` の部分項 `x'` と中身の比較に帰着する。 -/
theorem Fr.cmp {d : Cof} {h : T → T} (hf : Fr d h) {c : T} : ∀ x, isNF x → x < h c →
    (∀ v, x < h v) ∨ ∃ x', isNF x' ∧ (∀ l S, d = .Om l → B l S x → B l S x') ∧
      (d = .one → x = h x') ∧ ∀ v, (x < h v ↔ x' < v) ∧ (LB v x' → LB (h v) x) := by
  induction hf with
  | hole => exact fun x hx _ => .inr ⟨x, hx, fun _ _ _ h => h, fun _ => rfl, fun _ => ⟨.rfl, id⟩⟩
  | c0 hd _ ih => exact fun
    | Z, _, _ => .inl fun _ => trivial
    | P x0 _ _, hx, hlt => (ih _ hx.1 (lt_P_Z.1 hlt)).imp (fun h v => .inl (h v))
      fun ⟨x', h1, h2, _, H⟩ => ⟨x', h1, fun l S e hB => h2 l S e
        ((total x0 l).elim (B_of_lt hx.1) fun k => (hB.2 k).2.1), (absurd · hd),
        fun v => ⟨lt_P_Z.trans (H v).1, fun k => LB_P0 ((H v).2 k)⟩⟩
  | c1 hd hl _ ih => exact fun
    | Z, _, _ => .inl fun _ => trivial
    | P _ _ _, _, .inl k => .inl fun _ => .inl k
    | P _ _ _, hx, .inr ⟨rfl, .inl k⟩ => (ih _ hx.2.1 k).imp (fun h v => lt_P1 (h v))
      fun ⟨x', h1, h2, _, H⟩ => ⟨x', h1, fun l S e hB => h2 l S e (hB.2 (.inl (hl l e))).2.2,
        (absurd · hd), fun v => ⟨by simp [lt_P, irrefl, not_lt_Z, (H v).1], LB_P1 ∘ (H v).2⟩⟩
    | P _ _ _, _, .inr ⟨_, .inr ⟨_, k⟩⟩ => (not_lt_Z _ k).elim
  | c2 _ ih => exact fun
    | Z, _, _ => .inl fun _ => trivial
    | P _ _ _, _, .inl k => .inl fun _ => .inl k
    | P _ _ _, _, .inr ⟨rfl, .inl k⟩ => .inl fun _ => lt_P1 k
    | P _ _ _, hx, .inr ⟨rfl, .inr ⟨rfl, k⟩⟩ => (ih _ hx.2.2.1 k).imp (fun h v => lt_P2 (h v))
      fun ⟨x', h1, h2, h3, H⟩ => ⟨x', h1, fun l S e hB => h2 l S e hB.1, (congrArg _ <| h3 ·),
        fun v => ⟨by simp [lt_P, irrefl, (H v).1], LB_P2 ∘ (H v).2⟩⟩

theorem Fr.le {h : T → T} (hf : Fr .one h) {x : T} (hx : isNF x) (hlt : x < h (P Z Z Z)) :
    x ≤ h Z := by
  obtain k | ⟨x', -, -, e, H⟩ := hf.cmp x hx hlt
  · exact .inl (k Z)
  · cases x' with
    | Z => exact .inr (e rfl)
    | P => simpa [lt_P, not_lt_Z] using (H _).1.1 hlt

theorem Bach.of_lt {g : T → T} {b : T} (h : ∀ v, b < g v) : Bach g b :=
  ⟨⟨Z, h Z⟩, fun t => .inl (h t)⟩

theorem Bach.iter_lt {F : T → T} {b : T} (h : ∀ v, b < F v) : Bach (iter F) b :=
  .of_lt fun t => by cases t <;> exact h _

theorem Bach.lift {h g : T → T} {b x : T} (H : ∀ v, (b < h v ↔ x < v) ∧ (LB v x → LB (h v) b))
    (hx : Bach g x) : Bach (fun t => h (g t)) b :=
  ⟨hx.1.imp fun _ => (H _).1.2, fun t => (hx.2 t).imp (H _).1.2 (H _).2⟩

theorem Bach.iter {F : T → T} {b x : T} (H : ∀ v, (x < v → b < F v) ∧ (LB v x → LB (F v) b))
    (hx : Bach (iter F) x) : Bach (iter F) b :=
  ⟨hx.1.elim fun t ht => ⟨P Z Z t, (H _).1 ht⟩, fun
    | Z => .inr ((H _).2 (LB_Z x))
    | P _ _ t => (hx.2 t).imp (H _).1 (H _).2⟩

theorem Sh.bach {c b : T} {g : T → T} (h : Sh c .om g) (hb : isNF b) (hlt : b < c) : Bach g b := by
  cases h with
  | succ hk =>
    induction b with
    | Z => exact .iter_lt fun _ => trivial
    | P b0 b1 b2 _ _ ih =>
      obtain h | ⟨rfl, h | ⟨_, h⟩⟩ := id hlt
      · exact .iter_lt fun _ => .inl h
      · obtain h | rfl := hk.le hb.2.1 h
        · exact .iter_lt fun _ => lt_P1 h
        · exact .iter (fun _ => ⟨lt_P2, LB_P2⟩) (ih hb.2.2.1 (trans hb.2.2.2.2 hlt))
      · exact (not_lt_Z _ h).elim
  | @lim a k h hk hf hl =>
    let F x := h (P (k Z) x Z)
    have up w (hw : isNF w) (h : w < h (P (k (P Z Z Z)) Z Z)) (hB : B a (Bach (iter F)) w) :
        Bach (iter F) w := by
      obtain h' | ⟨x, hx, hx', -, H⟩ := hf.cmp w hw h
      · exact .iter_lt fun _ => h' _
      · have h := (H _).1.1 h
        cases x with
        | Z => exact .iter_lt fun _ => (H _).1.2 trivial
        | P x0 x1 x2 =>
          obtain h | rfl := hk.le hx.1 (lt_P_Z.1 h)
          · exact .iter_lt fun _ => (H _).1.2 (.inl h)
          · exact .iter (fun v => ⟨fun k => (H _).1.2 (lt_P1 k), fun k => (H _).2 (LB_P1 k)⟩)
              ((hx' _ _ rfl (B_mono (fun _ => id) hB hl)).2 (.inr rfl)).1
    have key w : isNF w → B a (· < h (P (k (P Z Z Z)) Z Z)) w → B a (Bach (iter F)) w := by
      induction w with
      | Z => exact fun _ _ => trivial
      | P d e f hd he hf => exact fun hN hB => ⟨hf hN.2.2.1 hB.1, fun k =>
          have ⟨h1, h2, h3⟩ := hB.2 k
          have h3 := he hN.2.1 h3
          ⟨up e hN.2.1 h1 h3, hd hN.1 h2, h3⟩⟩
    exact match b, hb, hlt with
    | Z, _, _ => .of_lt fun _ => trivial
    | P _ _ _, _, .inl h => .of_lt fun _ => .inl h
    | P _ b1 _, hb, .inr ⟨rfl, .inl h⟩ =>
      have ⟨⟨t, ht⟩, H⟩ := up b1 hb.2.1 h (key b1 hb.2.1 (B_mono (fun _ k => trans k h) hb.2.2.2.1))
      ⟨⟨t, lt_P1 ht⟩, fun t => (H t).imp lt_P1 LB_P1⟩
    | P _ _ _, _, .inr ⟨_, .inr ⟨_, h⟩⟩ => (not_lt_Z _ h).elim

theorem Bach_fund {a b : T} (ha : dom a = .om) (hb : isNF b) (h : b < a) : Bach (fund a) b := by
  obtain ⟨c, g, f, h1, h2, h3, h4⟩ := sh a (by rintro rfl; cases ha)
  rw [ha] at h1 h2; rw [h4]; rw [h3] at h
  obtain h' | ⟨x, hx, -, -, H⟩ := h2.cmp b hb h
  · exact .of_lt fun _ => h' _
  · exact .lift H (h1.bach hx ((H _).1.1 h))

theorem btw0 {a b c a' b' c' : T} : ∀ {e : T}, P a b c ≤ e → e ≤ P a' b' c' →
    ∃ e0 e1 e2, e = P e0 e1 e2 ∧ a ≤ e0 ∧ e0 ≤ a'
| Z, h, _ => (h.elim id nofun).elim
| P e0 e1 e2, h, h' =>
  ⟨e0, e1, e2, rfl, (le_P.1 h).imp id And.left, (le_P.1 h').imp id And.left⟩

theorem btw1 {a x w y z : T} : ∀ {e : T}, P a x w ≤ e → e ≤ P a y z →
    ∃ e1 e2, e = P a e1 e2 ∧ (x < e1 ∨ x = e1 ∧ w ≤ e2) ∧ (e1 < y ∨ e1 = y ∧ e2 ≤ z)
| Z, h, _ => (h.elim id nofun).elim
| P e0 e1 e2, h, h' => by
  rw [le_P] at h h'
  obtain h | ⟨rfl, h⟩ := h
  · exact absurd_le h (h'.imp id And.left)
  · exact ⟨e1, e2, rfl, h, (h'.resolve_left (irrefl _)).2⟩

theorem K_P1 {a b' b u y : T}
    (h : ∀ e, b' ≤ e → e ≤ b → e < y → B u (· < y) e → B u (· < y) b') :
    K (P a b' Z) (P a b Z) u y := by
  intro e he he' hB
  obtain ⟨e1, e2, rfl, he, he'⟩ := btw1 he he'
  have he := he.imp_right And.left
  exact ⟨trivial, fun k => have ⟨h1, h2, h3⟩ := hB.2 k
    ⟨le_lt he h1, h2, h e1 he (he'.imp_right And.left) h1 h3⟩⟩

theorem Fr.bd {d : Cof} {h : T → T} (hf : Fr d h) {c' c u y : T} (hK : K c' c u y) :
    K (h c') (h c) u y := by
  induction hf with
  | hole => exact hK
  | c0 _ _ ih =>
    intro e he he' hB
    obtain ⟨e0, _, _, rfl, he, he'⟩ := btw0 he he'
    exact ⟨trivial, fun k => have ⟨h3, h4, _⟩ := hB.2 (le_le k he)
      ⟨le_lt (Z_le _) h3, ih e0 he he' h4, trivial⟩⟩
  | c1 _ _ _ ih => exact K_P1 fun e he he' _ => ih e he he'
  | c2 _ ih =>
    intro e he he' hB
    obtain ⟨_, e2, rfl, h3 | ⟨rfl, h3⟩, h4⟩ := btw1 he he'
    · exact absurd_le h3 (h4.imp_right And.left)
    · exact ⟨ih e2 h3 (h4.resolve_left (irrefl _)).2 hB.1, hB.2⟩

theorem B_self {u s t : T} (h : B u (· < s) t)
    (H : ∀ e, t ≤ e → e ≤ s → B u (· < t) e → B u (· < t) t) : B u (· < t) t := by
  have key w : B u (· < s) w → (B u (· < t) w → B u (· < t) t) → B u (· < t) t := by
    induction w with
    | Z => exact fun _ k => k trivial
    | P a b c ha hb hc =>
      exact fun ⟨h1, h2⟩ K => hc h1 fun h1 => (total a u).elim
        (fun k => K ⟨h1, absurd_le k⟩) fun k =>
          have ⟨h2, h3, h4⟩ := h2 k
          ha h3 fun h3 => hb h4 fun h4 =>
            (total b t).elim (K ⟨h1, fun _ => ⟨·, h3, h4⟩⟩) (H b · (.inl h2) h4)
  exact key t h id

theorem lt_self {a b c c' : T} (h : isNF c) (hc : c < P a b c') : c < P a b c := by
  cases c with
  | Z => trivial
  | P => rw [lt_P] at *; obtain hc | ⟨rfl, hc | ⟨rfl, _⟩⟩ := hc <;> simp [*, h.2.2.2.2]

theorem B_of_index {l u : T} (hl : l < u) {S : T → Prop} : ∀ {t : T}, index_Prop l t → B u S t
| Z, _ => trivial
| P _ _ _, h => ⟨B_of_index hl h.2, fun k => absurd_le (le_lt h.1 hl) k⟩

theorem isNF_P1 {a b' b : T} (hN : isNF (P a b Z)) (h : isNF b') (hlt : b' < b)
    (hK : ∀ y, b' ≤ y → K b' b a y) : isNF (P a b' Z) :=
  ⟨hN.1, h, trivial, B_self (hK b (.inl hlt) b (.inl hlt) (.inr rfl) hN.2.2.2.1)
    (hK b' (.inr rfl)), trivial⟩

theorem Fr.sub {d : Cof} {h : T → T} (hf : Fr d h) {c : T} : isNF (h c) → isNF c := by
  induction hf with
  | hole => exact id
  | c0 _ _ ih => exact fun hN => ih hN.1
  | c1 _ _ _ ih => exact fun hN => ih hN.2.1
  | c2 _ ih => exact fun hN => ih hN.2.2.1

theorem Fr.nf {d : Cof} {h : T → T} (hf : Fr d h) {c' c : T} (hc : isNF c') (hlt : c' < c)
    (hK : ∀ u y, (∀ l, d = .Om l → l < u) → K c' c u y) : isNF (h c) → isNF (h c') := by
  induction hf with
  | hole => exact fun _ => hc
  | c0 _ _ ih => exact fun hN => ⟨ih hN.1, trivial, trivial, trivial, trivial⟩
  | @c1 a _ _ hl hf ih =>
    exact fun hN => isNF_P1 hN (ih hN.2.1) (hf.mono hlt) fun y _ => hf.bd (hK a y hl)
  | c2 hf ih => exact fun hN =>
      have h := ih hN.2.2.1
      ⟨hN.1, hN.2.1, h, hN.2.2.2.1, lt_self h (trans (hf.mono hlt) hN.2.2.2.2)⟩

theorem Fr.pred {k : T → T} (hk : Fr .one k) :
    (isNF (k (P Z Z Z)) → isNF (k Z)) ∧ ∀ u y, K (k Z) (k (P Z Z Z)) u y :=
  have hK u y : K Z (P Z Z Z) u y := fun _ _ _ _ => trivial
  ⟨hk.nf trivial trivial fun u y _ => hK u y, fun u y => hk.bd (hK u y)⟩

theorem iter_ind {X : T → Prop} {F : T → T} (h0 : X (F Z)) (h : ∀ x, X x → X (F x)) :
    ∀ t, X (iter F t)
| Z => h0
| P _ _ t => h _ (iter_ind h0 h t)

theorem Sh.nf {c t : T} {d : Cof} {g : T → T} (h : Sh c d g) (hc : isNF c)
    (ht : ∀ l, d = .Om l → isNF t ∧ index_Prop l t) :
    isNF (g t) ∧ ∀ u y, (∀ l, d = .Om l → l < u) → K (g t) c u y := by
  cases h with
  | one => exact ⟨trivial, fun _ _ _ _ _ _ _ => trivial⟩
  | Om hk => exact ⟨(ht _ rfl).1, fun u y h _ _ _ _ => B_of_index (h _ rfl) (ht _ rfl).2⟩
  | @succ a k hk =>
    have hP := isNF_P1 hc (hk.pred.1 hc.2.1) (hk.mono trivial) fun y _ => hk.pred.2 a y
    have ⟨w, hw, hw', H⟩ := iter_ind
      (X := fun x => ∃ w, x = P a (k Z) w ∧ isNF x ∧ ∀ u S, B u S (P a (k Z) Z) → B u S x)
      ⟨_, rfl, hP, fun _ _ => id⟩ (by
        rintro _ ⟨w, rfl, hw, H⟩
        exact ⟨_, rfl, ⟨hP.1, hP.2.1, hw, hP.2.2.2.1, lt_P2 hw.2.2.2.2⟩,
          fun u S h => ⟨H u S h, h.2⟩⟩) t
    exact ⟨hw', fun u y _ e he he' hB => H u _
      (K_P1 (fun e h1 h2 _ => hk.pred.2 u y e h1 h2) e (le_le (hw ▸ le_P1 (.inr rfl)) he) he' hB)⟩
  | @lim a k h hk hf hl =>
    let F x := h (P (k Z) x Z)
    have hF {x y} (h : x < y) : F x < F y := hf.mono (lt_P1 h)
    have hlt {x} : P (k Z) x Z < P (k (P Z Z Z)) Z Z := .inl (hk.mono trivial)
    let X w := (isNF (P a w Z) ∧ w < F w) ∧ ∀ u y e, w ≤ e → e ≤ h (P (k (P Z Z Z)) Z Z) → e < y →
      B u (· < y) e → B u (· < y) w
    have step w : X w → X (F w) := fun ⟨⟨h1, h2⟩, h3⟩ => by
      have hK {u y} (H : u ≤ k Z → w < y ∧ B u (· < y) w) :
          K (F w) (h (P (k (P Z Z Z)) Z Z)) u y := hf.bd fun e he he' hB => by
        obtain ⟨e0, _, _, rfl, he, he'⟩ := btw0 he he'
        exact ⟨trivial, fun k => have ⟨h5, h6⟩ := H k
          ⟨h5, hk.pred.2 u y e0 he he' (hB.2 (le_le k he)).2.1, h6⟩⟩
      refine ⟨⟨isNF_P1 hc (hf.nf ⟨hk.pred.1 (hf.sub hc.2.1).1, h1.2.1, trivial,
        B_mono (fun _ => id) h1.2.2.2.1 hl, trivial⟩ hlt (fun u y hu _ _ _ _ =>
          B_of_index (hu _ rfl) ⟨.inr rfl, trivial⟩) hc.2.1) (hf.mono hlt) fun y hy => hK fun _ =>
            have h := lt_le h2 hy
            ⟨h, B_mono (fun _ k => trans k h) h1.2.2.2.1⟩, hF h2⟩, fun u y e k1 k2 k3 k4 => ?_⟩
      have h := lt_le h2 k1
      exact hK (fun _ => ⟨trans h k3, h3 u y e (.inl h) k2 k3 k4⟩) e k1 k2 k4
    have h0 : X Z := ⟨⟨⟨hc.1, trivial, trivial, trivial, trivial⟩,
      le_lt (Z_le (h Z)) (hf.mono trivial)⟩, fun _ _ _ _ _ _ _ => trivial⟩
    have ⟨⟨h, _⟩, H⟩ := iter_ind (step _ h0) step t
    exact ⟨h, fun u y _ => K_P1 (H u y)⟩

theorem _root_.ExtendedBuchholz.isNF_fund {a t : T} (ha : isNF a)
    (ht : ∀ m, dom a = .Om m → isNF t ∧ index_Prop m t) : isNF (fund a t) := by
  by_cases h0 : a = Z
  · rw [h0]; trivial
  obtain ⟨c, g, h, h1, h2, h3, h4⟩ := sh a h0
  rw [h4]; rw [h3] at ha
  have ⟨k1, k2⟩ := h1.nf (h2.sub ha) ht
  exact h2.nf k1 (h1.lt fun l e => (ht l e).2) k2 ha

theorem index_of_lv {l : T} : ∀ {t : T}, isNF t → lv t ≤ l → index_Prop l t
| Z, _, _ => trivial
| P _ _ _, h, h' => ⟨h', index_of_lv h.2.2.1 (le_le (lv_mono h.2.2.2.2) h')⟩

theorem exists_gt : ∀ {x : T}, isNF x → ∃ t, isNF t ∧ (∀ l, index_Prop l x → index_Prop l t) ∧
    x < t ∧ ∀ a b, x < P a b x → t < P a b t
| Z, _ => ⟨P Z Z Z, ⟨trivial, trivial, trivial, trivial, trivial⟩, fun _ _ => ⟨Z_le _, trivial⟩,
  trivial, fun
    | P _ _ _, _, _ => .inl trivial
    | Z, P _ _ _, _ => lt_P1 trivial
    | Z, Z, _ => lt_P2 trivial⟩
| P _ _ _, h =>
  have ⟨t, h1, h2, h3, h4⟩ := exists_gt h.2.2.1
  have h5 := h4 _ _ h.2.2.2.2
  ⟨P _ _ t, ⟨h.1, h.2.1, h1, h.2.2.2.1, h5⟩, fun l h => ⟨h.1, h2 l h.2⟩, lt_P2 h3,
    fun _ _ h => h.imp_right (.imp_right (.imp_right fun ⟨e, _⟩ => ⟨e, h5⟩))⟩

theorem _root_.ExtendedBuchholz.exists_fundStep {a b : T} (hb : isNF b) (h : b < a) :
    ∃ t, (∀ m, dom a = .Om m → isNF t ∧ index_Prop m t) ∧
      (b < fund a t ∨ dom a = .one ∧ b = fund a t) := by
  cases ha : dom a with
  | om =>
    have ⟨⟨t, ht⟩, _⟩ := Bach_fund ha hb h
    exact ⟨t, nofun, .inl ht⟩
  | Om m =>
    have ⟨k, hk, e, hf, h0⟩ := sh_Om ha
    rw [h0] at h
    obtain h' | ⟨x, hx, -, -, H⟩ := hf.cmp b hb h
    · exact ⟨Z, fun _ _ => ⟨trivial, trivial⟩, .inl (h' Z)⟩
    · have ⟨t, h1, h2, h3, _⟩ := exists_gt hx
      refine ⟨t, fun | _, rfl => ⟨h1, h2 _ (index_of_lv hx ?_)⟩, .inl ((H _).1.2 h3)⟩
      have h := (H _).1.1 h
      cases x with
      | Z => exact Z_le _
      | P => exact e ▸ hk.le hx.1 (lt_P_Z.1 h)
  | _ =>
    obtain ⟨c, g, f, h1, h2, h3, h4⟩ := sh a fun e => not_lt_Z b (e ▸ h)
    rw [ha] at h1 h2
    cases h1 <;> exact ⟨Z, nofun, h4 ▸ (h2.le hb (h3 ▸ h)).imp_right (⟨rfl, ·⟩)⟩

theorem _root_.ExtendedBuchholz.fund_cofinal {m a b : T} (hd : dom a = .Om m) (hb : isNF b) (h : b < a) :
    ∃ t, isNF t ∧ index_Prop m t ∧ b < fund a t :=
  have ⟨t, ht, h⟩ := exists_fundStep hb h
  ⟨t, (ht m hd).1, (ht m hd).2, h.resolve_right fun h => nomatch hd.symm.trans h.1⟩

theorem _root_.ExtendedBuchholz.fund_cont {m a x y : T} (hd : dom a = .Om m) (hx : isNF x) (hy : isNF y)
    (hm : index_Prop m y) (h0 : dom y ≠ .zero) (h1 : dom y ≠ .one) (h : x < fund a y) :
    ∃ z, (isNF z ∧ index_Prop m z ∧ z < y) ∧ x < fund a z := by
  have ⟨_, _, _, hf, _⟩ := sh_Om hd
  have hZ : y ≠ Z := by rintro rfl; exact h0 rfl
  obtain h' | ⟨x', hx', -, -, H⟩ := hf.cmp x hx h
  · exact ⟨Z, ⟨trivial, trivial, (Z_le y).resolve_right hZ.symm⟩, h' Z⟩
  · have ⟨t, ht, h⟩ := exists_fundStep hx' ((H _).1.1 h)
    have hz := isNF_fund hy ht
    have hlt := fundStep_lt ⟨hZ, t, fun m e => (ht m e).2, rfl⟩
    refine ⟨_, ⟨hz, index_of_lv hz (le_le (lv_mono hlt) ?_), hlt⟩,
      (H _).1.2 (h.resolve_right fun h => h1 h.1)⟩
    cases y with
    | Z => exact Z_le m
    | P => exact hm.1

theorem transGen_lt {a b : T} (h : Relation.TransGen fundStep b a) : b < a := by
  induction h with
  | single h => exact fundStep_lt h
  | tail _ h ih => exact trans ih (fundStep_lt h)

theorem transGen_val {a b : {t : T // isNF t}}
    (h : Relation.TransGen (fun b a : {t : T // isNF t} => fundStep b.1 a.1) b a) :
    Relation.TransGen fundStep b.1 a.1 := by
  induction h with
  | single h => exact .single h
  | tail _ h ih => exact ih.tail h

theorem transGen_of_lt {a b : {t : T // isNF t}} :
    b.1 < a.1 → Relation.TransGen (fun b a : {t : T // isNF t} => fundStep b.1 a.1) b a := by
  induction a using fundStep_wellFounded.induction with
  | _ a ih =>
    intro h
    obtain ⟨t, ht, h'⟩ := exists_fundStep b.2 h
    have ha : fundStep (fund a.1 t) a.1 :=
      ⟨fun e => not_lt_Z _ (e ▸ h), t, fun m e => (ht m e).2, rfl⟩
    obtain h' | ⟨-, e⟩ := h'
    · exact .tail (ih ⟨_, isNF_fund a.2 ht⟩ ha h') ha
    · exact .single (e ▸ ha)

theorem _root_.ExtendedBuchholz.lt_iff_transGen {a b : T} (ha : isNF a) (hb : isNF b) :
    b < a ↔ Relation.TransGen fundStep b a :=
  ⟨fun h => transGen_val (transGen_of_lt (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) h), transGen_lt⟩

theorem _root_.ExtendedBuchholz.lt_iff_transGen_NF {a b : {t : T // isNF t}} :
    b.1 < a.1 ↔ Relation.TransGen (fun b a : {t : T // isNF t} => fundStep b.1 a.1) b a :=
  ⟨transGen_of_lt, fun h => transGen_lt (transGen_val h)⟩

/-- バッハマン性。`dom b` が `.Om` でなければ `u = Z` でよい。 -/
theorem _root_.ExtendedBuchholz.bachmann {a b t u : T} (hb : isNF b) (ha : dom a = .om) (h1 : fund a t < b)
    (h2 : b < a) (hu : ∀ l, dom b = .Om l → P l Z Z ≤ u) : fund a t ≤ fund b u :=
  (((Bach_fund ha hb h2).2 t).resolve_left fun h => irrefl _ (trans h h1)).2 u hu |>.resolve_left
    fun h => irrefl _ (h ▸ h1)

end T

#print axioms T_lt_total
#print axioms fund_mono
#print axioms fund_om_lt
#print axioms isNF_fund
#print axioms fund_cofinal
#print axioms fund_cont
#print axioms lt_iff_transGen
#print axioms lt_iff_transGen_NF
#print axioms bachmann

end ExtendedBuchholz
