-- PairReject
import ProximityPrize.SubmissionLower.HingeBase
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section PairReject
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable {u : ℕ}

def Tiers.test (h : Tiers) (b u a w l e p i j : ℕ) :=
  decide (admitted b u ∧ 0<e ∧ 4≤ i ∧ i≤ j ∧ j+u≤w ∧ w≤a ∧ w-u≤a-b ∧
    b*a<2130706433 ∧ l<4000000 ∧ Tiers.valid h.z h.levels=true ∧
    Tests.check (fun q => decide ((Biv.massFast a w-Biv.massFast (a-b) (w-u))*h.z ≤
      h.cap+Tiers.rebate a w b u h.z (q+3) h.levels)) (u-2)=true) &&
  plainNodeTest b u a w l e p (u*w/6) h.z &&
  h.levels.all (fun t => plainNodeTest b u a w l e p t.1 t.2)

theorem Tiers.node {o : Tiers} (hp : o.test b u a w l e p i j=true)
    (hq : q≤u) (hq' : 3≤q) (hn : n≤w) :
    ∃ k : ℕ, q*n<6*1*(k+1) ∧ plainOffer b u a w l e p k (o.rowFee w u q n) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨_,he,_⟩,hz⟩,ht⟩ := hp
  unfold rowFee
  generalize o.levels = xs at ht ⊢
  induction xs with
  | nil =>
    exact ⟨_,by have := Nat.mul_le_mul hq hn; omega,plainNode_sound he hz⟩
  | cons t xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ht
    rw [feeAt]
    split
    · rename_i h
      have hx : n≤(6*t.1+5)/q := le_trans h (min_le_right ..)
      have hy := (Nat.le_div_iff_mul_le (by omega : 0<q)).mp hx
      rw [Nat.mul_comm n] at hy
      exact ⟨t.1,by omega,plainNode_sound he ht.1⟩
    exact ih ht.2

theorem Tiers.reject {o : Tiers} (hh : Full family J H b u I₀) (g : Concrete k₀ family J)
    (hp : o.test b u a w l e p i j=true)
    (hn : 1000000*((p:ℚ)+4)<I₀.card)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hroof : h∈Banner.roof φ l a w (n+1)) (hn' : n≤w)
    (hd : d≤1007) (hm : e≤m)
    (ht : ∀z∈I₀,∀ i' j' : ℕ,47253*j'+d*i'≤o.rowFee w u (Banner.width H) n → hazard u*j'≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)) :
    h=0 := by
  by_contra h₀
  obtain ⟨k,hu,ho⟩ := node hp ((Banner.width_bound H).trans hh.index.le) (Plane.partial_width hh.derivative) hn'
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨had,hpos,_,_,_,_,_,hsmall,hbound,_,_⟩,_⟩,_⟩ := hp
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope hpos
  have hk₀ : 0<k := by exact_mod_cast ho.step
  refine (hcost.plainToll had hbound hμ hk₀ hk).not_gt
    (plain_select hh g hn had he hφ hf ρ h₀ hroof hsmall hbound hμ hk₀ hk hτ hu ?_)
  intro z hz i' j' hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
  have h₃ : κ*(μ*τ)<o.rowFee w u (Banner.width H) n+1 := hb.trans_lt (by linarith)
  have h₄ : hazard u*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr hm)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i' j' h₅ h₆

end Aster71.Swell
end
end PairReject

section PairBound
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

variable {o : Tiers}

theorem Trace.step [Module.Finite k V] (τ : Trace ρ fam D S)
    (h : Rich fam jets R H n) (g : Concrete k fam jets)
    (hn : ¬ toE H ∣ toE G)
    (hm : H.totalDegree≤a) (hw : Raw.index H≤w)
    (hc : Allows H.totalDegree (Raw.index H) G.totalDegree (Raw.index G) n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p i j=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hη : ∀ i,Precision (grid ρ i) (word ρ fam i) G (η i))
    (ha : Biv.allowed (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
    (hV : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w (131071+D.natDegree) b) :
    ∃ U : Submodule k (Labels k), U≤V ∧ (finrank k V ≤
      (l+1)*o.cost a w H.totalDegree (Raw.index H) i j+finrank k U ∧
      ∀ P ∈ U,Polynomial.C H ∣ P) := by
  have ht' := ht
  simp only [Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨had,he,hi,hj,hu,hA,hR,_,_,hx,hy⟩,_⟩,_⟩ := ht'
  have h8 : Raw.index H≤8 := by unfold admitted at had;omega
  have hf : toE G ∈ flat.frame E G.totalDegree (Raw.index G) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hv := visible_price h.full g.toSetup hf hn hc h.large
  let I₀ := visible (toE H) (toE G) jets (hits fam jets H)
  have hh : I₀.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0:ℚ)<I₀.card from lt_trans (by positivity) hv)
  have hs : I₀⊆hits fam jets H := (filter_subset _ _).trans (filter_subset _ _)
  have hh' := h.full.restrict hs hh
  have hr : ∀z ∈ I₀,eval (jets z) (pderiv 3 (toE H)) ≠0 :=
    fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2
  obtain ⟨L,hL,hEL,ψ,hψ,hf⟩ := field h.full.prime
  have h₁ : (toE H).totalDegree ≤ a := (base_degree _).le.trans hm
  have h₂ : idx (toE H) ≤ w := (base_index _).le.trans hw
  have h₃ (t : ℕ) := roof_increment hψ h.full.prime.ne_zero h₁ h₂ l t
  have h₄ (t : ℕ) := (view_increment hψ h.full.prime.ne_zero h₁ h₂ t).2
  simp_rw [base_degree,base_index] at h₃ h₄
  have hq := Plane.partial_width h.full.derivative
  have hQ := (width_bound (toE H)).trans h.full.index.le
  have h₅ : (∑ t ∈ range (w+1),increment a w H.totalDegree (Raw.index H) (width (toE H)) t *
      o.rowFee w (Raw.index H) (width (toE H)) t) ≤ o.cost a w H.totalDegree (Raw.index H) i j := by
    have hr := Tiers.savings h₄ hA hR hq hQ hw hx
    have hy' := of_decide_eq_true (Tests.checked hy
      (show width (toE H)-3 < Raw.index H-2 by omega))
    rw [Nat.sub_add_cancel hq] at hy'
    exact Nat.le_of_add_le_add_right (hr.trans hy')
  have h₆ := hV.trans archive_le
  refine ⟨_,inf_le_left, Banner.stair (project_faithful hψ h.toAtom) h₆
    (roof_start ψ l a w) (roof_mono ψ l a w) (fun _ => roof_finite) (fun t _ => h₃ t)
    (fun P hP => project_cap ψ (physically_le (h₆ hP))) h₅ ?_⟩
  intro t ht' y hy hy'
  refine Tiers.reject hh' g ht hv hr hψ hf ρ hy' ht' τ.wide le_rfl ?_
  exact fun z hz i' j' h1 h2 => τ.stair h8 hμ hη hψ ha hb hV hy hz h1 h2
end Aster71.Swell
end
end PairBound

section PairJoint
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

variable {o o' : Tiers}

structure Twins (b u n c v p L h : ℕ) : Prop where
  exists_data : ∃ (a w l m e δ i j x y : ℕ) (o o' : Tiers),
    Allows b u c v n x ∧ Allows c v b u p y ∧
    o.test b u a w l e x i j=true ∧ o'.test c v a w l e y i j=true ∧
    Biv.allowed (131071+h) L m e ∧ Funding (b+c) (u+v) L h l a w m e δ
      (o.cost a w b u i j+o'.cost a w c v i j)

theorem Trace.joint (τ : Trace ρ fam D S)
    (h : Rich fam jets R H n) (g : Rich fam jets R G p) (hc : IsRelPrime (toE H) (toE G))
    (q : Concrete k fam jets)
    (hs : Twins H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) D.natDegree) :
    False := by
  obtain ⟨a,w,l,m,e,δ,i,j,x,y,o,o',hx,hy,ht,hu,ha,hM⟩ := hs.exists_data
  have h0 := h.prime.ne_zero
  have g0 := g.prime.ne_zero
  have hdg := totalDegree_mul_of_isDomain h0 g0
  have hix := index_mul h0 g0
  let d := 131071+D.natDegree
  have he := altitude_mul h0 g0 d
  let L := altitude d H+altitude d G
  let b := limitAt d L m e+D.natDegree*a
  have hb := hM.meter.size
  have hw := hM.meter.width
  have hc' : IsRelPrime H G :=
    h.prime.irreducible.isRelPrime_iff_not_dvd.mpr (fun h' =>
      (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc) (map_dvd _ h'))
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  choose η hη using fun i => precision_exists g.toAtom (grid ρ i) (word ρ fam i)
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*(μ i+η i)) (H*G) D (S.swap l) l a w d b
  have hV : V ≤ physically k l a w d b := archive_le
  have hH : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w d b := fun _ hP => archive_factor h0 g0 hb hw hP
  have hG : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(η i+μ i)) G D
      (S.swap l) l a w d b := by
    simp_rw [add_comm (η _) (μ _)]
    exact fun _ hP => archive_factor g0 h0 (by omega) (by omega) (by rw [mul_comm G];exact hP)
  obtain ⟨U,hU,hx'⟩ := τ.step h q (h.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc)
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w) hx ht hμ hη ha rfl hH
  let _ : Module.Finite k U := Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hU
  obtain ⟨W,hW,hy'⟩ := τ.step g q (g.full.prime.irreducible.isRelPrime_iff_not_dvd.mp hc.symm)
    (by omega : G.totalDegree ≤ a) (by omega : Raw.index G ≤ w) hy hu hη hμ
    (by rw [add_comm (altitude _ G)];exact ha)
    (by rw [add_comm (altitude _ G)]) (hU.trans hG)
  have hz := product_stop hV hU hW hc' hx' hy'
  have hh (i : I) : μ i+η i ≤ (H*G).totalDegree+Raw.index (H*G) := by
    have := contact_bound h.toAtom (hμ i).divides
    have := contact_bound g.toAtom (hη i).divides
    omega
  change Funding _ _ L _ _ _ _ _ _ _ _ at hM
  unfold L at hM
  rw [←hdg,←hix,←he] at hM
  unfold V b L at hz
  rw [←he] at hz
  exact hz.not_gt (pair_surplus hh (cancel_pair_pole h.toAtom g.toAtom τ.nonzero)
    τ.positive hM.large hM.small hM.labels S.stable (fun i => (hμ i).times (hη i))
    IRSProfile.card_index hM.meter hM.whole hM.extra)

end Aster71.Swell
end
end PairJoint

section PairPlan
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


open Tests
variable {h L δ : ℕ}

theorem coupon {z : Block} (ht : a≤l) (hx : z.passes b u a w l 0 c i=true)
    (hh : h≤1007) (hl : i≤L) (hr : L≤z.top)
    (hd : (131071+h)*b≤L) :
    allowed (131071+h) L z.depth z.scale ∧
    Funding b u L h l a w z.depth z.scale z.charge c := by
  rcases z with ⟨m,e,j,δ⟩
  simp only [Block.passes,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨_,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
    unfold limitAt
    omega
  have hV := hm
  simp only [meterTest,Bool.and_eq_true,decide_eq_true_eq] at hV
  obtain ⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩ := hV
  exact ⟨allowed_down ha hr hh,meter_sound hm,hA,hR,ht,hw,
    Good.trapezoid ha hi hj (corner_sound hA hR h₀) (corner_sound hA hR h₁)
      (corner_sound hA hR h₂) (corner_sound hA hR h₃) hh hl hr hd⟩

theorem cheaper (hf : Funding b u L h l a w m e δ p) (hx : n≤p) :
    Funding b u L h l a w m e δ n := by
  refine { hf with extra := lt_of_le_of_lt ?_ hf.extra }
  unfold debit
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _)) _

structure Coupon where
  a : ℕ
  w : ℕ
  l : ℕ
  c : ℕ
  block : Block
  fst : Tiers
  snd : Tiers

def ready (b u : ℕ) : ℕ → List Coupon → Bool
  | i,[] => decide ((b+u)*178324 ≤ i)
  | i,z::zs => decide (z.a≤z.l) && z.block.passes b u z.a z.w z.l 0 z.c i &&
      ready b u z.block.top zs

def fitsOne (b u c v x y : ℕ) (z : Coupon) :=
  let i := z.w/3
  let j := 2*z.w/3
  z.fst.test b u z.a z.w z.l z.block.scale x i j &&
    z.snd.test c v z.a z.w z.l z.block.scale y i j &&
    decide (z.fst.cost z.a z.w b u i j + z.snd.cost z.a z.w c v i j ≤ z.c)

theorem available {zs : List Coupon} (hr : ready (b+c) (u+v) i zs=true)
    (hf : zs.all (fitsOne b u c v x y)=true) (hx : Allows b u c v n x) (hy : Allows c v b u p y)
    (hh : h≤1007) (hl : i≤L) (ht : L<(b+c+(u+v))*178324) (hd : (131071+h)*(b+c)≤L) :
    Twins b u n c v p L h := by
  induction zs generalizing i with
  | nil => rw [ready,decide_eq_true_eq] at hr;omega
  | cons z zs ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
    rw [List.all_cons,Bool.and_eq_true] at hf
    by_cases he : L≤z.block.top
    · have ⟨ha,hb⟩ := coupon hr.1.1 hr.1.2 hh hl he hd
      obtain ⟨hz,_⟩ := hf
      simp only [fitsOne,Bool.and_eq_true,decide_eq_true_eq] at hz
      exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hy,hz.1.1,hz.1.2,ha,cheaper hb hz.2⟩
    exact ih hr.2 hf.2 (by omega)

def JointPlan (b u n c v p : ℕ) :=
  Below b u (251+b) (109+u) n ∧ Below c v (251+c) (109+v) p ∧
    ∀ L h : ℕ,h≤1007 → (131071+h)*(b+c)≤L → L<(b+c+(u+v))*178324 →
      Twins b u n c v p L h

theorem planned {zs : List Coupon} (hr : ready (b+c) (u+v) (131071*(b+c)) zs=true)
    (hf : zs.all (fitsOne b u c v x y)=true)
    (hc : Allows b u c v n x ∧ Allows c v b u p y ∧
      Below b u (251+b) (109+u) n ∧ Below c v (251+c) (109+v) p) :
    JointPlan b u n c v p := by
  refine ⟨hc.2.2.1,hc.2.2.2,fun L h hh hd ht => available hr hf hc.1 hc.2.1 hh ?_ ht hd⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd

end Aster71.Swell
end
end PairPlan
