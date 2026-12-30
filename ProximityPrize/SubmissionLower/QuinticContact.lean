import ProximityPrize.SubmissionLower.ContactRational
import ProximityPrize.SubmissionLower.QuinticCurve
import ProximityPrize.SubmissionLower.ContactSites
import ProximityPrize.SubmissionLower.QuinticSupply
import ProximityPrize.SubmissionLower.ContactOrders
import ProximityPrize.SubmissionLower.ContactFactor
import ProximityPrize.SubmissionLower.WideSupply
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Interp
open Atlas71 Atlas71.Multi Finset Koala29.Contact
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial (aeval eval degreeOf)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ} {g : Decoders} {w : K} {Δ : Finset K}

def includePoly : Polynomial L →+* Ω :=
  (algebraMap BaseField Ω).comp (algebraMap (Polynomial L) BaseField)

theorem includePoly_injective : Function.Injective includePoly :=
  (algebraMap BaseField Ω).injective.comp (IsFractionRing.injective (Polynomial L) BaseField)

def centered (w z : K) := algebraMap K L (z-w)

theorem pair_eq (g : Decoders) (w z : K) :
    pair g w z = ![includePoly (Polynomial.C (centered w z)), includePoly (liftPoly (g z))] := rfl

theorem cap_weight {j : ℕ} (hi : j ≤ 1165) : weight72 j * 256 ≤ 1/50 := by
  have hq : quoteHeight71 j ≤ 1128 := by
    unfold quoteHeight71
    split_ifs <;> omega
  have hq' : (quoteHeight71 j : ℚ) ≤ 1128 := by exact_mod_cast hq
  norm_num [weight72,p7000]
  linarith

def parametrized (n : ℕ) (g : Decoders) (w z : K) : Fin 5 → Ω :=
  let ι := algebraMap (Polynomial L) BaseField
  let U := liftPoly (g z)
  let s := ι (Polynomial.C (algebraMap K L (z-w)))
  fun i => algebraMap BaseField Ω
    (![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^n] i)

theorem eval_transfer_aux (n : ℕ) (g : Decoders) (w z : K) (f : Global L) :
    aeval (parametrized n g w z) (transfer includePoly f) =
      includePoly (sample (liftPoly (g z)) (centered w z) (centered w z ^ n) f) := by
  rw [MvPolynomial.aeval_eq_eval,← transfer_eval _ _ _ _ (parametrized n g w z 2)]
  have h : parametrized n g w z =
      ![includePoly (liftPoly (g z)),includePoly (liftPoly (g z)).derivative,
      parametrized n g w z 2,includePoly (Polynomial.C (centered w z)),
      includePoly (Polynomial.C (centered w z ^ n))] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    let c := Polynomial.C (centered w z)
    have hc := map_pow (algebraMap BaseField Ω) (algebraMap (Polynomial L) BaseField c) n
    have hd := map_pow includePoly c n
    have he := congrArg includePoly (map_pow (Polynomial.C (R:=L)) (centered w z) n)
    exact hc.trans (hd.symm.trans he.symm)
  exact congrArg (fun x => eval x (transfer includePoly f)) h

theorem eval_transfer (g : Decoders) (w z : K) (f : Global L) :
    aeval (point g w z) (transfer includePoly f) =
      includePoly (sample (liftPoly (g z)) (centered w z) (centered w z ^ p7000) f) :=
  eval_transfer_aux p7000 g w z f

theorem descend (law : PlaneLaw P F d) (hy : planeY F = 1)
    (on₀ : On g w P Δ) {H : MvPolynomial (Fin 5) BaseField} {u : Ω}
    (hu : u ≠ 0) (he : MvPolynomial.map (algebraMap BaseField Ω) H = MvPolynomial.C u * F) :
    ∃ f : Global L, Prime f ∧ (∃ c : Ω, c ≠ 0 ∧ transfer includePoly f = MvPolynomial.C c*F) ∧
      degreeOf 2 f = 1 ∧ degreeOf 3 f = planeA F ∧
      degreeOf 4 f = planeB F ∧ f.support.sup Koala29.Contact.jet = planeX F ∧
      ∀ z ∈ Δ, sample (liftPoly (g z)) (centered w z) (centered w z ^ p7000) f = 0 := by
  obtain ⟨f,hf,hdiv,hprop,hz,ha,hb,hq⟩ :=
    primitive (K:=L) (algebraMap BaseField Ω) hu he law.prime law.free
  refine ⟨f,hf,hprop,hz.trans hy,ha,hb,hq.trans ?_,?_⟩
  · refine Finset.sup_congr rfl ?_
    intro i hi
    have h₂ := Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans law.free.le)
    change i 0 + i 1 = i 0 + i 1 + i 2
    rw [h₂,add_zero]
  intro z hz
  apply includePoly_injective
  rw [map_zero,←eval_transfer]
  obtain ⟨D,hD⟩ := hdiv
  change transfer includePoly f = F*D at hD
  rw [hD,map_mul,on₀ z hz F law.mem,zero_mul]


theorem quote_from_chord {r : I → K} {Γ : Finset K}
    {B V : Polynomial K} {G₀ : Decoders} {a j : ℕ}
    (h : Chord r g Γ B V G₀ a w)
    (hits : ∀ z ∈ Γ, 178315 ≤ (marks r (g z)).card)
    (hsize : a+j=B.natDegree) (lo : 1004 ≤ j) (hi : j ≤ 1165) (hs : Δ ⊆ Γ) :
    Quote Δ (fun z => ![includePoly (Polynomial.C (centered w z)),
      includePoly (liftPoly (g z))]) (weight72 j) := by
  intro f hf hw hv
  refine simple_bound72 (h:=j) h hits (by omega) (by omega) (by omega) hs hf hw ?_
  intro z hz
  rw [MvPolynomial.aeval_eq_eval,pair_eq]
  exact hv z hz

end Iris71.Geo.Radial.Interp
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Interp
open Atlas71 Atlas71.Multi Finset Koala29.Contact
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open K1_14_1 (PoleData nodeL MarkResidues)
open scoped Classical
variable {h : ℕ} {r : K1.I → K} {g : Decoders} {t : Finset K} {w : K}

def poleSide (D : PoleData h) (hh : h < K1.p) (i : Fin 2) :
    Side L (RootsOf (D.block i)) h :=
  Side.fromRoots (D.block i) (D.constant i) (D.slope i) (D.offset i)
    (IsAlgClosed.splits _) (D.degree i) (D.determinant i)
    (fun n hn he hz => (not_le_of_gt (he.trans_lt hh))
      (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff L K1.p n).mp hz)))

def poleSites (D : PoleData h) (hh : h < K1.p)
    (hn : ∀ j i, (D.block j).eval (nodeL i) ≠ 0) (r : K1.I → K) :
    Sites L K1.I (RootsOf (D.block 0)) (RootsOf (D.block 1)) h :=
  Sites.fromSides nodeL (fun i => algebraMap K L (r i)) (poleSide D hh 0) (poleSide D hh 1)
    (Fintype.card_fin _) ((algebraMap K L).injective.comp K1.node.injective)
    Subtype.val_injective Subtype.val_injective D.coprime (hn 0) (hn 1)

theorem poleSites_marked (D : PoleData h) (hh : h < K1.p)
    (hn : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    {T : ℕ} {z : K} (hr : MarkResidues D (z-w) (g z))
    (hc : T ≤ (marks r (g z)).card) :
    (poleSites D hh hn r).marked T (centered w z) ((centered w z)^2130706433) (liftPoly (g z)) := by
  refine ⟨⟨marks r (g z),hc,?_⟩,hr 0,hr 1⟩
  intro i hi
  change (liftPoly (g z)).eval (nodeL i) = algebraMap K L (r i)
  have h := (Finset.mem_filter.mp hi).2
  dsimp only [liftPoly,nodeL]
  rw [Polynomial.eval_map_apply,h]

theorem sites_available {B V : Polynomial K} {F : Decoders} {a T : ℕ}
    (ch : Chord r g t B V F a w) (agree : ∀ z ∈ t, T ≤ (marks r (g z)).card)
    (hh : h < K1.p) (lo : h ≤ B.natDegree) (hi : B.natDegree ≤ a+h) :
    ∃ (D : PoleData h) (hn : ∀ j i, (D.block j).eval (nodeL i) ≠ 0),
      (∀ z ∈ t, (liftPoly (g z)).natDegree ≤ 131071+h) ∧
      ∀ z ∈ t, (poleSites D hh hn r).marked T (centered w z) ((centered w z)^2130706433)
        (liftPoly (g z)) := by
  obtain ⟨D,_,hn,hr,_⟩ := Atlas71.Lift.Mixed7112.lift_charts ch lo
  refine ⟨D,hn,?_,fun z hz => poleSites_marked D hh hn (hr z hz) (agree z hz)⟩
  intro z hz
  rw [liftPoly,Polynomial.natDegree_map]
  have := ch.degree z hz
  omega
end Iris71.Geo.Radial.Interp
end
end

set_option autoImplicit false

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow Ruling
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Quintic
variable {F : R} {H : Raw} {G : Root F} {a b : ℕ}
theorem rational_graph_witness [Fact (Irreducible (plane F))]
    (law : Law F (jetH H) (topH H) (botH H) G) (hf : F ∣ includeRaw H) (hh : Flow.Fits H 5 1 a b) :
    ∃ L T den num : V₃, Data F H G a b L T den num ∧
      includeRaw H = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots (-T) ∧
      L ∣ den*T^2*pderiv 0 L := by
  obtain ⟨L,T,h,hl,ht⟩ := split_linear (dims_raw hh)
  have h' : Flow.Fits (pderivX H) 5 1 a b := fun e he => hh e (support_pderivX_subset _ he)
  obtain ⟨U,W,hs,hu,hw⟩ := split_linear (dims_raw h')
  have hr := eq_root hf h
  have hn := numerator_eval h hs hr
  have hb := bottom_eq h
  have hd := law.bottom_ne
  rw [hb,residue_base] at hd
  have hm : (2:V₃)*L ≠ 0 := by intro hz;rw [hz,map_zero] at hd;contradiction
  have hL := right_ne_zero_of_mul hm
  have hnum := numerator_bound hl ht hu hw
  obtain ⟨den,num,g,hcop,hden,hN⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hm (numerator L T U W)
  have hgd : g*den ≠ 0 := by rwa [hden]
  have hg := left_ne_zero_of_mul hgd
  have hde := right_ne_zero_of_mul hgd
  have hhg (x : Fin 3) : degreeOf x g + degreeOf x den = degreeOf x L := by
    rw [←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
      show (2:V₃)=C (2:Ω) by rw [map_ofNat],degreeOf_C,zero_add]
  refine ⟨L,-T,den,num,?_,by rw [neg_neg]; exact h,cleared_derivative L T U W g den num hden hN⟩
  refine ⟨hL,hde,hcop,hr,?_,?_,hl,fun x => by rw [degreeOf_neg]; exact ht x,?_,?_⟩
  · have hbal := law.balance.equation
    rw [hb,residue_base] at hbal
    have h₀ : inject F L ≠ 0 := inject_ne hL
    have h₁ : inject F den ≠ 0 := inject_ne hde
    have h₂ : inject F g ≠ 0 := inject_ne hg
    rw [map_div₀]
    change (inject F L ^ 2)⁻¹ * (inject F num / inject F den) = G
    apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
    apply mul_left_cancel₀ h₂
    rw [←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
    ring
  · intro z hz
    have hactive := hz.active
    rw [hb,eval_base,←hden,map_mul] at hactive
    exact right_ne_zero_of_mul hactive
  · intro x
    have := hhg x
    have := hl x
    omega
  intro x
  by_cases he : num = 0
  · simp [he]
  have hh' := hnum x
  rw [←hN,degreeOf_mul_eq hg he] at hh'
  have := hhg x
  omega

end Quintic
end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow
open Koala29.Contact Koala29.Contact.Rational
open scoped Polynomial Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {P : Ideal R} {F : R} {H : Flow.Raw} {G : Root F}
  [Fact (Irreducible (plane F))]

theorem Data.classify {L T den num : V₃} {a b : ℕ} {k : Type} [Field k] {φ : Polynomial k →+* Ω}
    {f : Koala29.Contact.Global k} {w : Ω}
    (g : Data F H G a b L T den num)
    (hlin : includeRaw H = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots (-T))
    (hdv : L ∣ den*T^2*pderiv 0 L)
    (hsmall : degreeOf 0 den ≤ 2)
    (graph : InGraph P F H)
    (hφ : Function.Injective φ)
    (hprime : Prime f) (hz : degreeOf 2 f = 1)
    (hw : w ≠ 0) (htr : transfer φ f = MvPolynomial.C w * F) :
    SmallFactors (bi k (Koala29.Contact.layer 1 f)) := by
  obtain ⟨u,hu,he⟩ := graph.lift.proportional graph.proportional
  exact classify_linear (coeffEmbed_inj φ hφ)
    (fun n hn hn' => Flow.nat_ne hn (by unfold p7000; omega))
    hw hu htr he hlin (bi_transfer φ hz) (relation hprime hz)
    g.lead g.live hdv (g.lead_bound 0) hsmall
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow
open Koala29.Contact Koala29.Contact.Rational
open scoped Classical
variable {P : Ideal R} {F : R} {H : Flow.Raw} {d : ℕ}

theorem factors_of_narrow {k : Type} [Field k] {φ : Polynomial k →+* Ω}
    {f : Koala29.Contact.Global k} {w : Ω}
    (hor : ¬ Wide.Orthogonal F H) (l : PlaneLaw P F d) (graph : InGraph P F H)
    (hx : planeX F = 5) (hy : planeY F = 1)
    (hφ : Function.Injective φ) (hprime : Prime f) (hz : degreeOf 2 f = 1)
    (hw : w ≠ 0) (htr : transfer φ f = MvPolynomial.C w * F) :
    SmallFactors (bi k (Koala29.Contact.layer 1 f)) := by
  obtain ⟨G,law⟩ := make_law l graph (by omega)
  letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
  have h := graph.lift.fits law.free
  rw [hx,hy] at h
  obtain ⟨L,T,den,num,g,hlin,hdv⟩ := rational_graph_witness law graph.proportional h
  have hsmall : degreeOf 0 den ≤ 2 := by
    by_contra! hbad
    exact hor ⟨G,law,L,T,den,num,g,hbad⟩
  exact g.classify hlin hdv hsmall graph hφ hprime hz hw htr
end Iris71.Geo.Radial.Quintic
end
end

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h : ℕ} {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem small_price (hor : ¬ Orthogonal F H) (cutoff : 1024 ≤ h) (hu : h ≤ 1165)
    (hx : planeX F = 5) (hy : planeY F = 1)
    (ha' : planeA F ≤ 11000) (hb' : planeB F ≤ 80) (on₀ : On g s P Γ)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s)
    (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : (a+1024 ≤ B₀.natDegree ∧ 1024 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P) :
    Γ.card < 730*100000000000000 := by
  obtain ⟨c,hc,hprop⟩ := graph.lift.proportional graph.proportional
  obtain ⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩ :=
    Interp.descend (H:=H) law hy on₀ hc hprop
  have hsmall := factors_of_narrow hor law graph hx hy includePoly_injective hprime hz hw htr
  rw [hx] at hq
  let m := B₀.natDegree - a
  have hl : 1004 ≤ m := by unfold m; omega
  have hu' : m ≤ 1165 := by unfold m; omega
  have heq : a + m = B₀.natDegree := by unfold m; omega
  have hm : m < K1.p := hu'.trans_lt (show 1165 < K1.p by decide)
  obtain ⟨D,hn,hg,hh⟩ := sites_available (h:=m) ch agree hm (by omega) heq.ge
  let z := poleSites D hm hn r
  let k := 131071 + m
  have hf := altitude_floor hz hq k (by unfold k; omega)
  let x := altitude k f₀ - (5*k-1)
  have hX : altitude (131071+m) f₀ = 5*(131071+m)-1+x := (Nat.add_sub_of_le hf).symm
  letI : NeZero (2:K1_14.L) := ⟨by
    intro h2
    have h2' := (CharP.cast_eq_zero_iff K1_14.L K1.p 2).mp (by simpa using h2)
    exact (show ¬ K1.p ∣ 2 by decide) h2'⟩
  have order := z.quintic hl hu' hprime hz hq hX hsmall
  have bound := Q5.graph_renew_80 z hl hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
    hX.ge order includePoly includePoly_injective Γ (fun t => K1_14.liftPoly (g t))
    (centered s) (fun t ht => hg t (hs ht)) hon (fun t ht => hh t (hs ht))
    (quote_from_chord ch agree heq hl hu' hs) (weight_nn72 m) (cap_weight hu')
  exact lt_of_le_of_lt (Nat.le_add_right _ _) bound

end Iris71.Geo.Radial.Quintic.Wide.Catalog
end

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable {K I J R E τ : Type} [Field K] [Infinite K] [Field E] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {h x : ℕ}

namespace Q5

theorem bill1 {a b : ℕ} (ha : a ≤ 11000) (hb : b ≤ 2) :
    1065353215+33*a < 2130706433 ∧
    2305*(1065353215+33*a+2130706433*(12122+33*b))+256+2130706433*2900*b <
      600*100000000000000 := by omega

theorem graph_renew_1 (z : Sites K I J R h)
    (hl : 1024 ≤ h) (hu : h ≤ 1165) (hF : Prime F)
    (hz : degreeOf 2 F=1) (hq : F.support.sup jet=5)
    (ha : degreeOf 3 F ≤ 11000) (hb : degreeOf 4 F ≤ 2)
    (hx : 5*(131071+h)-1+x ≤ altitude (131071+h) F)
    (hs : ∀ r : I → ℕ, z.atOrder F 6 r → 50*(∑ i, r i)+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+1018)+71*x)
    (φ : Polynomial K →+* E) (hφ : Function.Injective φ)
    (Δ : Finset τ) (g : τ → Polynomial K) (s : τ → K)
    (hg : ∀ t ∈ Δ, (g t).natDegree ≤ (131071+h))
    (hon : ∀ t ∈ Δ, sample (g t) (s t) (s t ^ 2130706433) F = 0)
    (hits : ∀ t ∈ Δ, z.marked 178315 (s t) (s t ^ 2130706433) (g t))
    {w : ℚ} (hquote : Quote Δ (fun t => ![φ (Polynomial.C (s t)),φ (g t)]) w)
    (hw : 0 ≤ w) (hmax : w * 256 ≤ 1/50) :
    Δ.card + 2130706433*2900*degreeOf 4 F < 600*100000000000000 := by
  have hh := floorrenew (by omega) hu
  have u := Window.of_prime (q:=4) (A:=1065353216) (B:=12123)
    (k:=(131071+h)) (U:=(16226664+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
  have hcost := costrenew_80 z u (by omega) hu ha (hb.trans (by decide)) hx (hs _ (z.hasOrder u))
  obtain ⟨hwide,hfee⟩ := bill1 ha hb
  have hh' : (16226664+244*h)/(131071+h)+33*4=256 := by omega
  have hc := z.price_graph (q:=4) u hF hz hq hcost (by omega) (by decide)
    (by decide) (by decide) hwide φ hφ Δ g s hg hon hits (by omega)
    hquote hw (by rw [hh'];norm_num;exact hmax)
  rw [hh'] at hc
  omega

end Q5
end Koala29.Contact
end

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d h : ℕ} {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem unit_price (hor : ¬ Orthogonal F H) (cutoff : 1024 ≤ h) (hu : h ≤ 1165)
    (hx : planeX F = 5) (hy : planeY F = 1)
    (ha' : planeA F ≤ 11000) (hb' : planeB F ≤ 2) (on₀ : On g s P Γ)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s)
    (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : (a+1024 ≤ B₀.natDegree ∧ 1024 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (law : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P) :
    Γ.card < 600*100000000000000 := by
  obtain ⟨c,hc,hprop⟩ := graph.lift.proportional graph.proportional
  obtain ⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩ :=
    Interp.descend (H:=H) law hy on₀ hc hprop
  have hsmall := factors_of_narrow hor law graph hx hy includePoly_injective hprime hz hw htr
  rw [hx] at hq
  let m := B₀.natDegree - a
  have hl : 1004 ≤ m := by unfold m; omega
  have hu' : m ≤ 1165 := by unfold m; omega
  have heq : a + m = B₀.natDegree := by unfold m; omega
  have hm : m < K1.p := hu'.trans_lt (show 1165 < K1.p by decide)
  obtain ⟨D,hn,hg,hh⟩ := sites_available (h:=m) ch agree hm (by omega) heq.ge
  let z := poleSites D hm hn r
  let k := 131071 + m
  have hf := altitude_floor hz hq k (by unfold k; omega)
  let x := altitude k f₀ - (5*k-1)
  have hX : altitude (131071+m) f₀ = 5*(131071+m)-1+x := (Nat.add_sub_of_le hf).symm
  letI : NeZero (2:K1_14.L) := ⟨by
    intro h2
    have h2' := (CharP.cast_eq_zero_iff K1_14.L K1.p 2).mp (by simpa using h2)
    exact (show ¬ K1.p ∣ 2 by decide) h2'⟩
  have order := z.quintic hl hu' hprime hz hq hX hsmall
  have bound := Q5.graph_renew_1 z (by omega) hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
    hX.ge order includePoly includePoly_injective Γ (fun t => K1_14.liftPoly (g t))
    (centered s) (fun t ht => hg t (hs ht)) hon (fun t ht => hh t (hs ht))
    (quote_from_chord ch agree heq hl hu' hs) (weight_nn72 m) (cap_weight hu')
  exact lt_of_le_of_lt (Nat.le_add_right _ _) bound

end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
end
