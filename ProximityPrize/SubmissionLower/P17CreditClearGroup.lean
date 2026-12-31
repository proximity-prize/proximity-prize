import ProximityPrize.SubmissionLower.P17CreditStagesGroup
import ProximityPrize.SubmissionLower.P16CreditCrown

section PartP16CreditClear
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {A U p d e x : ℕ} {W : Trial}

def Clear (W : Trial) (A U : ℕ) :=
  Taxed W A U ∧ 0<A ∧ 0<U ∧ limits W (fun b u => graphI b u (W.price u) true) = true

theorem Clear.close (hw : Clear W A U) (g : Concrete k f y) (hr : Seed f y R)
    (hp : Reserve f y R P W)
    (ha : R.totalDegree ≤ A + P.totalDegree) (hu : ix R ≤ U + ix P)
    (hn : (hits f y P).card + 295 + W.price U < target) : False := by
  obtain ⟨Q,hQ⟩ := hr.retry_cap g.toSetup hp.divides hu hn
  obtain ⟨hx,hL⟩ := hQ.focus_tax g hr hw.1 hw.2.1 hw.2.2.1
    (by rw [limitA,if_neg (Nat.ne_of_gt hw.2.1)];exact ha)
    (by rw [limitU,if_neg (Nat.ne_of_gt hw.2.2.1)];exact hu) hp
  exact hx.large.not_ge (hx.graph g hr (graph_sound (of_decide_eq_true (limits_sound hw.2.2.2 (hx.possible hr hL))))
    (fun _ => rfl))

theorem remaining (g : Setup f jets) (h : Rich f jets R H p) (hF : Seed f jets (Q*P))
    (hc : IsRelPrime (toE H) (toE Q))
    (hb : Below H.totalDegree (ix H) (295+H.totalDegree) (128+ix H) p) : H ∣ P := by
  rcases h.prime.dvd_or_dvd (return_factor hF g h hb) with hq|hp
  · have hu : IsUnit (toE H) := hc dvd_rfl (map_dvd _ hq)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.large)
    exact False.elim ((hu.map (MvPolynomial.eval (jets z))).ne_zero (mem_filter.mp hz).2)
  exact hp

theorem remove (g : Concrete k f jets) (h : Rich f jets R H p)
    (q : Rich f jets R Q x) (hF : Seed f jets (Q*P))
    (hc : IsRelPrime (toE H) (toE Q))
    (hb : Below H.totalDegree (ix H) (295+H.totalDegree) (128+ix H) p)
    (ha : P.totalDegree ≤ A + H.totalDegree) (hu : ix P ≤ U + ix H)
    (h₁ : W.r ≤ H.totalDegree+Q.totalDegree)
    (h₂ : W.t ≤ ix H+ix Q)
    (h₃ : Ahead H.totalDegree (ix H) p W.z)
    (h₄ : Ahead Q.totalDegree (ix Q) x W.z)
    (hn : (hits f jets H).card + (hits f jets Q).card + 295 + W.price U < target)
    (hw : Clear W A U) : False := by
  have hd := remaining g.toSetup h hF hc hb
  have he : H*Q ∣ Q*P := by rw [mul_comm H];exact mul_dvd_mul_left Q hd
  have hp := (h.prior g.toSetup h₃.sound).two (q.prior g.toSetup h₄.sound) hc
  rw [←map_mul] at hp
  have hP := right_ne_zero_of_mul hF.ne
  refine hw.close g hF (P:=H*Q) ⟨he,hp.narrow le_rfl le_rfl h₁ h₂ le_rfl⟩ ?_ ?_ ?_
  · rw [totalDegree_mul_of_isDomain q.prime.ne_zero hP,
      totalDegree_mul_of_isDomain h.prime.ne_zero q.prime.ne_zero];omega
  · rw [index_mul q.prime.ne_zero hP,index_mul h.prime.ne_zero q.prime.ne_zero];omega
  have hx : (hits f jets (H*Q)).card ≤ (hits f jets H).card+(hits f jets Q).card := by
    unfold hits
    rw [locus_mul]
    exact card_union_le ..
  omega

end Pine71.Credits
end
end PartP16CreditClear

section PartP16CreditDispatch
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

def Dispatch (W : Trial) (A U m : ℕ) :=
  ∀ {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [CharP E 2130706433] [Infinite E] {f : Family} {y : K → Coord → E}
    {R P : Form k} {i : ℕ},
    Concrete k f y → Seed f y R → Reserve f y R P W →
    R.totalDegree ≤ A + P.totalDegree → ix R ≤ i + ix P →
    m ≤ i → i ≤ U → (hits f y P).card + 295 + W.price i < target → False

theorem Clear.dispatch (hw : Clear W A U) : Dispatch W A U 0 := by
  intro k E _ _ _ _ _ _ f y R P i g hr hp ha hu _ hi hn
  obtain ⟨Q,hQ⟩ := hr.retry_cap g.toSetup hp.divides hu hn
  obtain ⟨hx,hL⟩ := hQ.focus_tax g hr hw.1 hw.2.1 hw.2.2.1
    (by rw [limitA,if_neg (Nat.ne_of_gt hw.2.1)];exact ha)
    (by rw [limitU,if_neg (Nat.ne_of_gt hw.2.2.1)];omega) hp
  exact hx.large.not_ge (hx.graph g hr (graph_sound (of_decide_eq_true (limits_sound hw.2.2.2 (hx.possible hr hL))))
    (fun _ => rfl))

def passOn (W V : Trial) (A U m B J b u : ℕ) := decide (
  graphI b u (W.price u) true ∨
    (graphI b u (W.price m - V.price (m-u)) true ∧
     V.price (m-u) ≤ W.price m ∧ V.c ≤ W.c ∧ u≤m ∧
     V.r ≤ W.r+b ∧ V.t ≤ W.t+u ∧ W.z ≤ V.z ∧
     Ahead b u (W.price u) V.z ∧ A≤B+b ∧ U≤J+u))

theorem carry (hc : V.c ≤ W.c) (hi : m ≤ i) (hu : u ≤ m) :
    W.price m + V.price (i-u) ≤ W.price i + V.price (m-u) := by
  have he : V.price (i-m) ≤ W.price (i-m) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  have ha := W.price_add m (i-m)
  have hb := V.price_add (m-u) (i-m)
  rw [show m+(i-m)=i by omega] at ha
  rw [show m-u+(i-m)=i-u by omega] at hb
  omega

theorem handoff (hw : Taxed W A U) (ha : 0<A) (hu : 0<U) (hv : Dispatch V B J 0)
    (hk : limits W (passOn W V A U m B J) = true) : Dispatch W A U m := by
  intro k E _ _ _ _ _ _ f y R P i g hr hp hA hU hm hi hn
  obtain ⟨Q,hQ⟩ := hr.retry_cap g.toSetup hp.divides hU hn
  obtain ⟨hx,hL⟩ := hQ.focus_tax g hr hw ha hu
    (by rw [limitA,if_neg (Nat.ne_of_gt ha)];exact hA)
    (by rw [limitU,if_neg (Nat.ne_of_gt hu)];omega) hp
  have ho := limits_sound hk (hx.possible hr hL)
  unfold passOn at ho
  rcases of_decide_eq_true ho with hd|⟨hg,hg₁,hc,hj,hb,ht,hz,hy,hd,hl⟩
  · exact hx.large.not_ge (hx.graph g hr (graph_sound hd) (fun _ => rfl))
  have h₀ := hx.graph g hr (graph_sound hg) (fun _ => rfl)
  have he := hp.prior.narrow le_rfl le_rfl le_rfl le_rfl hz
  have hf := he.two (hx.prior g.toSetup hy.sound) hQ.coprime
  rw [←map_mul] at hf
  have hnP := ne_zero_of_dvd_ne_zero hr.ne hp.divides
  refine hv (P:=P*Q) (i:=i-ix Q) g hr
    ⟨hQ.joint,hf.narrow le_rfl le_rfl hb ht le_rfl⟩ ?_ ?_ (Nat.zero_le _) (by omega) ?_
  · rw [totalDegree_mul_of_isDomain hnP hx.prime.ne_zero];omega
  · rw [index_mul hnP hx.prime.ne_zero];omega
  have hh : (hits f y (P*Q)).card ≤ (hits f y P).card+(hits f y Q).card := by
    unfold hits
    rw [locus_mul]
    exact card_union_le ..
  have := carry hc hm hj
  omega

end Pine71.Credits
end
end PartP16CreditDispatch

section PartP16CreditBid
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

structure Bid where
  plan : Trial
  degree : ℕ
  height : ℕ
  floor : ℕ
  ready : if plan.c=0 then (0<plan.r ∧ 0<plan.t ∧ overpaid plan.z plan.r plan.t)
    else Dispatch plan degree height floor

def bid (h : Dispatch W A U m) (h₀ : W.c≠0) : Bid :=
  ⟨W,A,U,m,by rw [if_neg h₀];exact h⟩

def excessBid (r t z : ℕ) (h : 0<r ∧ 0<t ∧ overpaid z r t) : Bid :=
  ⟨⟨0,r,t,z,[]⟩,295,128,0,h⟩

def tollDelay (b u p : ℕ) := Tests.fee b u 144500 63000 / (720*p-Tests.fee b u b u)

def Bid.width (D : Bid) (U v : ℕ) := max D.floor (U-v)

def Bid.value (D : Bid) (n U v : ℕ) :=
  if D.plan.c=0 then target else target - (n+296+D.plan.price (D.width U v))

def Bid.usable (D : Bid) (b u p e v x A U : ℕ) :=
  let z := tollDelay b u p
  let j := tollDelay e v x
  A≤D.degree+e ∧ D.width U v ≤ D.height ∧
  D.plan.r≤b+e ∧ D.plan.t≤u+v ∧
  Ahead b u p z ∧ Ahead e v x j ∧
  z*b+j*e≤D.plan.z*(b+e) ∧ z*u+j*v≤D.plan.z*(u+v)

instance (D : Bid) : Decidable (D.usable b u p e v x A U) := by
  unfold Bid.usable
  dsimp only
  infer_instance

variable {D : Bid}

theorem Bid.lower (g : Concrete k f y) (hr : Seed f y R)
    (h : Rich f y R H p) (hQ : Rich f y R Q x)
    (hc : IsRelPrime (toE H) (toE Q)) (hd : H*Q ∣ R)
    (ha : R.totalDegree ≤ A+H.totalDegree) (hu : ix R ≤ U+ix H)
    (hn : (hits f y H).card ≤ n)
    (hD : D.usable H.totalDegree (ix H) p Q.totalDegree (ix Q) x A U) :
    D.value n U (ix Q) < (hits f y Q).card := by
  obtain ⟨hb,hm,hr',ht,h₁,h₂,h₃,h₄⟩ := hD
  have hp := (h.prior g.toSetup h₁.sound).pool (hQ.prior g.toSetup h₂.sound) hc h₃ h₄
  have Hready := D.ready
  split at Hready
  · exact (over_reject g.toSetup hp Hready.1 Hready.2.1 hr' ht Hready.2.2).elim
  rename_i hne
  rw [←map_mul] at hp
  have hh : (hits f y (H*Q)).card ≤ (hits f y H).card+(hits f y Q).card := by
    unfold hits
    rw [locus_mul]
    exact card_union_le ..
  by_contra! hsmall
  refine Hready (P:=H*Q) (i:=D.width U (ix Q)) g hr
    ⟨hd,hp.narrow le_rfl le_rfl hr' ht le_rfl⟩ ?_ ?_ (le_max_left ..) hm ?_
  · rw [totalDegree_mul_of_isDomain h.prime.ne_zero hQ.prime.ne_zero];omega
  · rw [index_mul h.prime.ne_zero hQ.prime.ne_zero];unfold Bid.width;omega
  have := hQ.large
  rw [Bid.value,if_neg hne] at hsmall
  omega

def Bid.bump (D : Bid) (b u p n e v A U x : ℕ) :=
  if D.usable b u p e v x A U then max x (D.value n U v) else x

def climb (b u p n e v A U : ℕ) (x : ℕ) (ds : List Bid) :=
  ds.foldl (fun x D => D.bump b u p n e v A U x) x

theorem reach (g : Concrete k f y) (hr : Seed f y R)
    (h : Rich f y R H p) (hQ : Rich f y R Q x)
    (hc : IsRelPrime (toE H) (toE Q)) (hd : H*Q ∣ R)
    (ha : R.totalDegree ≤ A+H.totalDegree) (hu : ix R ≤ U+ix H)
    (hn : (hits f y H).card ≤ n) (ds : List Bid) :
    climb H.totalDegree (ix H) p n Q.totalDegree (ix Q) A U x ds < (hits f y Q).card := by
  induction ds generalizing x with
  | nil => exact hQ.large
  | cons D l ih =>
    unfold climb
    rw [List.foldl_cons]
    apply ih
    refine ⟨hQ.toAtom,hQ.full,?_⟩
    unfold Bid.bump
    split
    · exact max_lt hQ.large (Bid.lower g hr h hQ hc hd ha hu hn (by assumption))
    exact hQ.large

end Pine71.Credits
end
end PartP16CreditBid
