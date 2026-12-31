import ProximityPrize.SubmissionLower.FS16FastScalar29C
set_option Elab.async false

/- TowerStair -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71.Bevel.Tilt.Stair
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise



def ringBox (z p r c d : ℕ) := d ≤ z ∧ c+d ≤ p ∧ c+2*d ≤ r

structure Cuts where
  zBound : ℕ
  p : ℕ
  R : ℕ
  near : R ≤ 2*zBound+1
  admits : ℕ → ℕ → Prop
  ask : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  outer : ∀ c d, admits c d → d ≤ zBound ∧ c+2*d ≤ R
  inner : ∀ c d, ringBox zBound p R c d → admits c d
  bound : ∀ w m a b c d, ringBox zBound p R c d → ask w m a b c d ≤ Tickets.Fourth.fee w zBound p R m a b c d
  pick : ∀ w m a b c d, admits c d →
    ∃ z P r, z ≤ zBound ∧ p ≤ P ∧ r ≤ R ∧ r ≤ 2*z+1 ∧ ringBox z P r c d ∧
      ask w m a b c d = Tickets.Fourth.fee w z P r m a b c d ∧
      ∀ c' d', ringBox z P r c' d' → admits c' d'

def base (z p r : ℕ) (hr : r ≤ 2*z+1) : Cuts where
  zBound := z
  p := p
  R := r
  near := hr
  admits := ringBox z p r
  ask := fun w m a b c d => Tickets.Fourth.fee w z p r m a b c d
  outer := fun _ _ h => ⟨h.1,h.2.2⟩
  inner := fun _ _ h => h
  bound := fun _ _ _ _ _ _ _ => Nat.le_refl _
  pick := fun _ _ _ _ _ _ h =>
    ⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hr,h,rfl,fun _ _ h' => h'⟩

def plus (cutFrame : Cuts) (z p r : ℕ) (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1) : Cuts where
  zBound := z
  p := p
  R := r
  near := hn
  admits := fun c d => cutFrame.admits c d ∨ ringBox z p r c d
  ask := fun w m a b c d =>
    let u := cutFrame.ask w m a b c d
    let v := Tickets.Fourth.fee w z p r m a b c d
    if cutFrame.admits c d then if ringBox z p r c d then min u v else u else v
  outer := by
    intro c d h
    rcases h with he|he
    · have hh := cutFrame.outer c d he
      exact ⟨Nat.le_trans hh.1 hz,Nat.le_trans hh.2 hr⟩
    exact ⟨he.1,he.2.2⟩
  inner := fun _ _ h => Or.inr h
  bound := by
    intro w m a b c d h
    by_cases he : cutFrame.admits c d
    · simp only [ite_eq_left he,ite_eq_left h]
      omega
    simp only [ite_eq_right he]
    exact Nat.le_refl _
  pick := by
    intro w m a b c d h
    by_cases he : cutFrame.admits c d
    · obtain ⟨z',p',r',hz',hp',hr',hn',hb',eq',hi'⟩ := cutFrame.pick w m a b c d he
      by_cases hv : ringBox z p r c d
      · rcases Nat.le_total (cutFrame.ask w m a b c d) (Tickets.Fourth.fee w z p r m a b c d) with hle|hle
        · refine ⟨z',p',r',Nat.le_trans hz' hz,Nat.le_trans hp hp',Nat.le_trans hr' hr,hn',hb',?_,
            fun i j h' => Or.inl (hi' i j h')⟩
          simp only [ite_eq_left he,ite_eq_left hv,Nat.min_eq_left hle]
          exact eq'
        · refine ⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hn,hv,?_,fun _ _ h' => Or.inr h'⟩
          simp only [ite_eq_left he,ite_eq_left hv,Nat.min_eq_right hle]
      · refine ⟨z',p',r',Nat.le_trans hz' hz,Nat.le_trans hp hp',Nat.le_trans hr' hr,hn',hb',?_,
          fun i j h' => Or.inl (hi' i j h')⟩
        simp only [ite_eq_left he,ite_eq_right hv,eq']
    refine ⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hn,h.resolve_left he,?_,fun _ _ h' => Or.inr h'⟩
    simp only [ite_eq_right he]

variable {a b c d w m h i j l n p q r z : ℕ} {cutFrame : Cuts}

theorem feeInter {zBound P R : ℕ} (h : ringBox z p r c d) (hz : z ≤ zBound) (hp : p ≤ P) (hr : r ≤ R) (hn : r ≤ 2*z+1)
    (w m a b : ℕ) :
    Tickets.Fourth.fee w z p r m a b c d =
      max (Tickets.Fourth.fee w z P r m a b c d) (Tickets.Fourth.fee w zBound p R m a b c d) := by
  unfold ringBox at h
  have he := Tickets.Fourth.capMeet
    (by omega : z-d ≤ zBound-d) (by omega : p-(c+d) ≤ P-(c+d))
    (by omega : r-(c+2*d) ≤ R-(c+2*d)) (by omega : r-(c+2*d)+c ≤ 2*(z-d)+1)
    a b (w-(b+2*c+3*d))
  unfold Tickets.Fourth.fee Tickets.Fourth.saved
  rw [he]
  omega

theorem mixInter (h : ringBox cutFrame.zBound p cutFrame.R c d) (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r)
    (w m a b : ℕ) :
    Tickets.Fourth.fee w cutFrame.zBound p cutFrame.R m a b c d =
      max (cutFrame.ask w m a b c d) (Tickets.Fourth.fee w z p r m a b c d) := by
  have h₀ : ringBox cutFrame.zBound cutFrame.p cutFrame.R c d := ⟨h.1,Nat.le_trans h.2.1 hp,h.2.2⟩
  have h₁ := cutFrame.bound w m a b c d h₀
  have h₂ := feeInter h hz hp hr cutFrame.near w m a b
  obtain ⟨z',p',r',hz',hp',hr',hn',hb',eq',hi'⟩ := cutFrame.pick w m a b c d (cutFrame.inner c d h₀)
  have h₃ : ringBox z' p r' c d := ⟨hb'.1,h.2.1,hb'.2.2⟩
  have h₄ := feeInter h₃ (Nat.le_trans hz' hz) (Nat.le_trans hp hp') (Nat.le_trans hr' hr) hn' w m a b
  have h₅ := feeInter h₃ hz' (Nat.le_refl p) hr' hn' w m a b
  omega

def pass (cutFrame : Cuts) (c d : ℕ) := cutFrame.admits c d
def fee (w : ℕ) (cutFrame : Cuts) (m a b c d : ℕ) := cutFrame.ask w m a b c d

theorem winner (hp : pass cutFrame c d) (w m a b : ℕ) :
    ∃ z p r, d ≤ z ∧ c+d ≤ p ∧ c+2*d ≤ r ∧
      fee w cutFrame m a b c d = Tickets.Fourth.fee w z p r m a b c d ∧
      ∀ c' d', d' ≤ z → c'+d' ≤ p → c'+2*d' ≤ r → pass cutFrame c' d' := by
  obtain ⟨z,p,r,_,_,_,_,hh,he,hi⟩ := cutFrame.pick w m a b c d hp
  exact ⟨z,p,r,hh.1,hh.2.1,hh.2.2,he,fun i j h₁ h₂ h₃ => hi i j ⟨h₁,h₂,h₃⟩⟩

theorem reduce {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {J : Jet R} {S : Submodule K R} (hp : J.Hit)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h a b c d, b+2*c+3*d ≤ w → pass cutFrame c d → h < fee w cutFrame m a b c d →
      J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ w) (hc : pass cutFrame c d) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ w → pass cutFrame c d → w-(b+2*c+3*d)< i → w-(c+2*d)<j →
      J.raw h a b c d ∈ S from this (w+1) (w+1) _ _ _ _ _ hw hc (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ h₃ h₄
      by_cases hh : h < fee w cutFrame m a b c d
      · exact hs _ _ _ _ _ h₁ h₂ hh
      obtain ⟨z,p,r,hd,hct,hcp,he,hn⟩ := winner h₂ w m a b
      rw [he] at hh
      apply Tickets.Fourth.exchange hp h₁ hd hct hcp (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2 hcp2
      have hu := hn c' d' h₈ hct2 hcp2
      by_cases h₉ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₆ hu (by omega) (by omega)
      exact ih (w+1) _ _ _ _ _ h₆ hu (by omega) (by omega)


def tiles (n w : ℕ) (cutFrame : Cuts) (L : ℕ) :=
  (Bevel.tiles n w w w L).filter fun x => pass cutFrame (x 2) (x 3)
theorem tile {x : Shape} {L : ℕ} : x ∈ tiles n w cutFrame L ↔
    x.degree ≤ n ∧ ord x ≤ w ∧ pass cutFrame (x 2) (x 3) ∧ x.degree+(x 1+x 2+x 3) ≤ L := by
  rw [tiles,mem_filter,Bevel.tile,ord_eq]
  constructor
  · rintro ⟨⟨ha,hw,_,_,hl⟩,hp⟩
    exact ⟨ha,hw,hp,hl⟩
  · rintro ⟨ha,hw,hp,hl⟩
    exact ⟨⟨ha,hw,by omega,by omega,hl⟩,hp⟩
theorem sliceTiles (n w z p r L : ℕ) :
    Tilt.tiles n w z p r L =
    (Bevel.tiles n w w w L).filter fun x => ringBox z p r (x 2) (x 3) := by
  ext x
  rw [Tilt.tile,mem_filter,Bevel.tile,ringBox,ord_eq]
  omega

local notation "Coord" => Fin 4

variable {k : Type} [Field k] {L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



def charge (w : ℕ) (cutFrame : Cuts) (L m : ℕ) (x : Shape) :=
  let i := offset L x.degree
  fee w cutFrame (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) := ∑ x ∈ tiles n w cutFrame L,charge w cutFrame L m x
def keys (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) := (tiles n w cutFrame L).sigma (fun x => range (charge w cutFrame L m x))
theorem keys_card (m : ℕ) : (keys n w cutFrame L m).card = bill n w cutFrame L m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys n w cutFrame L m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α n w cutFrame L m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α n w cutFrame L m) ≤ bill n w cutFrame L m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles n w cutFrame L) (hi : i < charge w cutFrame L m x) (α : k) :
    col α m x i ∈ targets α n w cutFrame L m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w cutFrame L m := by

  let q := a+b+c+d
  let i := offset L q
  have hi : i ≤ a := by
    unfold i offset q
    omega
  let J := unitJet α
  let U := (targets α n w cutFrame L m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α n w cutFrame L m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → pass cutFrame c d →
      h < fee w cutFrame (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α n w cutFrame L m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : i+a+b+c+d+(b+c+d) ≤ L := by
          have hi' : i = 2*q-L := rfl
          omega
        have hq : q ≤ n := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ n by omega,hw,hc,he'⟩
      rw [charge,deg_eq]
      change h < fee w cutFrame (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
      rw [heq,show offset L q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := reduce (h:=h) (a:=a-i) (contact α) hz hs hw hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α n w cutFrame L m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w cutFrame L m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w cutFrame L m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times (L:=L) α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hc
    (by omega)
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles n w cutFrame L) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α n w cutFrame L m := by
  obtain ⟨ha,hw,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring



/-- Pay the fourth cap and the slope on the same monomial. -/
def volume (a w : ℕ) (cutFrame : Cuts) (L d n : ℕ) :=
  ∑ x ∈ tiles a w cutFrame L, (n-d*x.degree)


theorem billBase (n w z p r L m : ℕ) (hr : r ≤ 2*z+1) :
    bill n w (base z p r hr) L m = Tilt.bill n w z p r L m := by
  rw [bill,Tilt.bill,tiles,sliceTiles] <;> rfl
theorem volumeBase (n w z p r L d H : ℕ) (hr : r ≤ 2*z+1) :
    volume n w (base z p r hr) L d H = Tilt.volume n w z p r L d H := by
  rw [volume,Tilt.volume,tiles,sliceTiles] <;> rfl

theorem inCommon (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (c d : ℕ) :
    ringBox cutFrame.zBound p cutFrame.R c d ↔ cutFrame.admits c d ∧ ringBox z p r c d := by
  constructor
  · intro hh
    exact ⟨cutFrame.inner _ _ ⟨hh.1,hh.2.1.trans hp,hh.2.2⟩,hh.1.trans hz,hh.2.1,hh.2.2.trans hr⟩
  · rintro ⟨he,hv⟩
    have hh := cutFrame.outer c d he
    exact ⟨hh.1,hv.2.1,hh.2⟩

theorem billStep (n w L m : ℕ) (cutFrame : Cuts) (z p r : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1) :
    bill n w (plus cutFrame z p r hz hp hr hn) L m + Tilt.bill n w cutFrame.zBound p cutFrame.R L m =
      bill n w cutFrame L m + Tilt.bill n w z p r L m := by
  unfold bill Tilt.bill
  simp only [tiles,sliceTiles,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : cutFrame.admits (x 2) (x 3)
  · by_cases hv : ringBox z p r (x 2) (x 3)
    · have hh := (inCommon hz hp hr (x 2) (x 3)).mpr ⟨he,hv⟩
      have hx := mixInter hh hz hp hr w (m-offset L x.degree) (x 0-offset L x.degree) (x 1)
      simp only [pass,plus,he,hv,hh,true_or,ite_true,charge,fee,Tilt.charge,hx]
      omega
    · simp [pass,plus,charge,fee,he,hv,inCommon hz hp hr]
  · by_cases hv : ringBox z p r (x 2) (x 3)
    · simp [pass,plus,charge,fee,Tilt.charge,he,hv,inCommon hz hp hr]
    · simp [pass,plus,he,hv,inCommon hz hp hr]

theorem volumeStep (n w L d H : ℕ) (cutFrame : Cuts) (z p r : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1) :
    volume n w (plus cutFrame z p r hz hp hr hn) L d H + Tilt.volume n w cutFrame.zBound p cutFrame.R L d H =
      volume n w cutFrame L d H + Tilt.volume n w z p r L d H := by
  unfold volume Tilt.volume
  simp only [tiles,sliceTiles,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : cutFrame.admits (x 2) (x 3) <;> by_cases hv : ringBox z p r (x 2) (x 3) <;>
    simp [pass,plus,he,hv,inCommon hz hp hr]


theorem splitSolve {a b c d e : ℕ} (h : a+b = c+d) (he : c+d = e+b) : a=e :=
  Nat.add_right_cancel (h.trans he)

theorem tailSolve {a b c d e u : ℕ} (h : a+(b+u) = c+(d+u)) (he : c+d = e+b) : a=e := by
  rw [← Nat.add_assoc,← Nat.add_assoc] at h
  exact splitSolve (Nat.add_right_cancel h) he

theorem billSolve (cutFrame cutNext : Cuts) (z p r zBound R : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1)
    (hY : cutNext = plus cutFrame z p r hz hp hr hn) (hZ : cutFrame.zBound = zBound) (hR : cutFrame.R = R)
    {n w L m a b c d : ℕ}
    (h₀ : bill n w cutFrame L m = a) (h₁ : Tilt.bill n w z p r L m = b)
    (h₂ : Tilt.bill n w zBound p R L m = c) (h₃ : a+b=d+c) :
    bill n w cutNext L m = d := by
  subst cutNext zBound R
  have h := billStep n w L m cutFrame z p r hz hp hr hn
  rw [h₀,h₁,h₂] at h
  exact splitSolve h h₃

theorem longSolve (cutFrame cutNext : Cuts) (z p r zBound R : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1)
    (hY : cutNext = plus cutFrame z p r hz hp hr hn) (hZ : cutFrame.zBound = zBound) (hR : cutFrame.R = R)
    {n w L m a b c d v : ℕ}
    (h₀ : bill n w cutFrame L m = a) (h₁ : Tilt.bill n w z p r L m = b+v)
    (h₂ : Tilt.bill n w zBound p R L m = c+v) (h₃ : a+b=d+c) :
    bill n w cutNext L m = d := by
  subst cutNext zBound R
  have h := billStep n w L m cutFrame z p r hz hp hr hn
  rw [h₀,h₁,h₂] at h
  exact tailSolve h h₃

theorem volumeSolve (cutFrame cutNext : Cuts) (z p r zBound R : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1)
    (hY : cutNext = plus cutFrame z p r hz hp hr hn) (hZ : cutFrame.zBound = zBound) (hR : cutFrame.R = R)
    {n w L K H a b c d : ℕ}
    (h₀ : volume n w cutFrame L K H = a) (h₁ : Tilt.volume n w z p r L K H = b)
    (h₂ : Tilt.volume n w zBound p R L K H = c) (h₃ : a+b=d+c) :
    volume n w cutNext L K H = d := by
  subst cutNext zBound R
  have h := volumeStep n w L K H cutFrame z p r hz hp hr hn
  rw [h₀,h₁,h₂] at h
  exact splitSolve h h₃

variable {ι : Type} {C N : ℕ}
def facetCollect (k : Type) [Field k] (a w : ℕ) (cutFrame : Cuts) (L d n : ℕ) :=
  seriesSpace k (tiles a w cutFrame L) (fun x => n-d*x.degree)

instance facetFinite : Module.Finite k (facetCollect k a w cutFrame L d n) := space_finite

theorem facetPhysical (hz : cutFrame.zBound ≤ l) :
    facetCollect k a w cutFrame L d n ≤ Contact.physical k a w l d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  obtain ⟨hd,hw,h₃,_⟩ := tile.mp ha
  exact ⟨Contact.entry.mpr ⟨hd,hw,(cutFrame.outer _ _ h₃).1.trans hz⟩,hb⟩

theorem facetMapped (α β : k) (a w : ℕ) (cutFrame : Cuts) (L m d n : ℕ) :
    (facetCollect k a w cutFrame L d n).map (channel α β m) ≤ targets α a w cutFrame L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem facetEstimate [Fintype ι] (pin msg : ι → k) (hz : cutFrame.zBound ≤ l)
    (a w L m d n : ℕ) :
    volume a w cutFrame L d n ≤ Fintype.card ι * bill a w cutFrame L m +
      finrank k (vault pin msg m a w l d n) := by
  rw [show volume a w cutFrame L d n = finrank k (facetCollect k a w cutFrame L d n)
    from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=facetCollect k a w cutFrame L d n)
    (W:=vault pin msg m a w l d n) (fun i => channel (pin i) (msg i) m)
    (fun _ hF he => mem_vault.mpr
      ⟨facetPhysical hz hF,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)

theorem facetBound [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144)
    (hz : cutFrame.zBound ≤ l) (hb : bill a w cutFrame L m = c) (hv : volume a w cutFrame L d n = C)
    (hu : 262144*c+N ≤ C) :
    N ≤ finrank k (vault pin msg m a w l d n) := by
  have h := facetEstimate pin msg hz a w L m d n
  rw [hi,hb,hv] at h
  omega

end FS16Aster71.Bevel.Tilt.Stair
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Finset Module
open scoped Classical
variable {a w z p R y m c C : ℕ}
theorem facetTail (hg : Guards a w z p R y m) (hr : Rim a w z p R m)
    (ha : Hinge.allowed a w z p m = true)
    (ht : m+w ≤ a+2*z+4) (hs : m+w+y ≤ a+4*z)
    (hp : packed36 w z p R m = 36*(C:ℤ))
    (hv : Hinge.value a w z p m = 12*((c+C+fastLine a w y m:ℕ):ℤ)) :
    bill a w z p R (a+w-y) m = c + Hinge.correction a w p m := by
  have h := Hinge.bill_value (Hinge.allowed_scope ha)
  rw [facetNoTrim ht,hv,fastLine_eq] at h
  have h₁ := balance hr
  rw [reindex hr] at h₁
  rw [packed_eq] at hp
  have h₂ := delta hr
  rw [flat,charge_sum hg,split_gain,facetNoSurplus hs] at h₂
  omega


end FS16Aster71.Bevel.Tilt
end
end
