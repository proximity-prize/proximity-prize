import ProximityPrize.SubmissionLower.P16QuinticRow0
import ProximityPrize.SubmissionLower.P16BevelTangent
set_option Elab.async false
set_option linter.all false

section
section UnitSurfaceSquare
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace.Footprint
open MvPolynomial Finset Koala73.Geometry Filter
open scoped Classical
local notation "J" => Fin 4
local notation "Indices" => (Fin 4 →₀ ℕ)
variable {E : Type} [Field E] {I : Ideal (MvPolynomial J E)}
  {S : Set Indices} {n c q m : ℕ} {u : Indices}
  {i j : J}


theorem two (hs : IsLowerSet S) (hc : 0 < c) (hb : (tags S n c).card < c)
    (hu : u ∈ S) (hij : i < j) (hi : n ≤ u i) (hj : n ≤ u j) :
    ∃ p : ↥(tags S n c), sample p.val.1 p.val.2.1 p.val.2.2 (u i) (u j) = u := by
  let a (b : J) : Fin c := ⟨if b=i ∨ b=j then 0 else u b,by
    split
    · exact hc
    · exact third_small hs hc hb hu hij hi hj b (by tauto) (by tauto)⟩
  have he : (i,j,a) ∈ tags S n c := by
    refine tag.mpr ⟨hij,by simp [a],by simp [a],hs ?_ hu⟩
    intro b
    change sample i j a n n b ≤ u b
    rw [at_slot]
    by_cases h : b=i
    · subst b;simpa using hi
    by_cases h' : b=j
    · subst b;simpa [h] using hj
    simp [a,h,h']
  refine ⟨⟨_,he⟩,?_⟩
  change sample i j a (u i) (u j) = u
  ext b
  rw [at_slot]
  by_cases h : b=i
  · subst b;simp
  by_cases h' : b=j
  · subst b;simp [h]
  simp [a,h,h']

def one (i : J) (a : J → Fin n) (x : ℕ) : Indices :=
  Finsupp.equivFunOnFinite.symm (fun b => if b=i then x else (a b).val)

theorem one_index (hn : 0 < n) (h : ¬∃ i j : J,i<j ∧ n ≤ u i ∧ n ≤ u j) :
    ∃ (i : J) (a : J → Fin n), one i a (u i) = u := by
  have pick : ∃ i : J, ∀ b : J,b≠i → u b<n := by
    by_cases hh : ∃ i,n ≤ u i
    · obtain ⟨i,hi⟩ := hh
      refine ⟨i,fun b hb => ?_⟩
      by_contra! h'
      rcases lt_or_gt_of_ne hb with h₁|h₁
      · exact h ⟨b,i,h₁,h',hi⟩
      exact h ⟨i,b,h₁,hi,h'⟩
    exact ⟨0,fun b _ => lt_of_not_ge (fun hb => hh ⟨b,hb⟩)⟩
  obtain ⟨i,hi⟩ := pick
  let a (b : J) : Fin n := ⟨if b=i then 0 else u b,by split;exact hn;exact hi b ‹_›⟩
  refine ⟨i,a,?_⟩
  ext b
  change (if b=i then u i else (a b).val) = u b
  by_cases h' : b=i
  · subst b;simp
  simp [a,h']

theorem range_bound {A : Type} [Fintype A] (f : A → Indices) :
    (Set.range f).ncard ≤ Fintype.card A := by
  rw [←Set.image_univ]
  exact (Set.ncard_image_le).trans (by rw [Set.ncard_univ,Nat.card_eq_fintype_card])

theorem upper (hs : IsLowerSet S) (hc : 0 < c) (hn : 0 < n)
    (hb : (tags S n c).card < c) (m : ℕ) :
    {e : Indices | e ∈ S ∧ e.degree ≤ m}.ncard ≤
    (tags S n c).card*(m+1)^2 + (4*n^4)*(m+1) := by
  let f : (↥(tags S n c) × Fin (m+1) × Fin (m+1)) → Indices := fun v =>
    sample v.1.val.1 v.1.val.2.1 v.1.val.2.2 v.2.1.val v.2.2.val
  let g : (J × (J → Fin n)) × Fin (m+1) → Indices := fun v =>
    one v.1.1 v.1.2 v.2.val
  have sub : {e : Indices | e ∈ S ∧ e.degree ≤ m} ⊆ Set.range f ∪ Set.range g := by
    intro e he
    let x (b : J) : Fin (m+1) := ⟨e b,Nat.lt_succ_of_le ((Finsupp.le_degree b e).trans he.2)⟩
    by_cases h : ∃ i j : J,i<j ∧ n ≤ e i ∧ n ≤ e j
    · obtain ⟨i,j,hij,hi,hj⟩ := h
      obtain ⟨p,hp⟩ := two hs hc hb he.1 hij hi hj
      exact Or.inl ⟨(p,x i,x j),hp⟩
    obtain ⟨i,a,ha⟩ := one_index hn h
    exact Or.inr ⟨((i,a),x i),ha⟩
  refine (Set.ncard_le_ncard sub ((Set.finite_range f).union (Set.finite_range g))).trans ?_
  refine (Set.ncard_union_le _ _).trans ((Nat.add_le_add (range_bound f) (range_bound g)).trans ?_)
  simp [Fintype.card_fun,pow_two]

theorem floor (hd : dim I = 2) (hc : 0 < c) (hn : 0 < n)
    (ha : 2*((c:ℚ)-1) < affineDegree I) :
    c ≤ (tags (MonomialOrder.degLex.standardExponents I) n c).card := by
  let S := MonomialOrder.degLex.standardExponents I
  let a := (tags S n c).card
  by_contra! hb
  have hd' : (affineHilbertPolynomial I).natDegree = 2 := hd
  have hu : (affineHilbertPolynomial I).coeff 2 ≤ a := by
    apply Pole.coeff_quad_le hd'.le (b:=2*a+(4:ℚ)*n^4) (c:=a+(4:ℚ)*n^4)
    filter_upwards [eventually_eval_affineHilbertPolynomial I] with m hm
    rw [hm,affineHilbertFunction_eq_standard_count]
    have h := upper (MonomialOrder.degLex.isLowerSet_standardExponents I) hc hn hb m
    refine (Nat.cast_le.mpr h).trans (le_of_eq ?_)
    dsimp only [a,S]
    push_cast
    ring
  have hv : (a:ℚ) + 1 ≤ c := by exact_mod_cast (show a+1 ≤ c from hb)
  rw [affineDegree,Polynomial.leadingCoeff,hd'] at ha
  norm_num [Nat.factorial] at ha
  linarith

theorem lower (hd : dim I = 2) (hc : 0 < c) (hn : 4*c+2*q ≤ n)
    (ha : 2*((c:ℚ)-1) < affineDegree I) :
    c*(q+1)^2 ≤ affineHilbertFunction I n := by
  rw [affineHilbertFunction_eq_standard_count]
  exact (Nat.mul_le_mul_right _ (floor hd hc (by omega : 0 < n) ha)).trans
    (many (MonomialOrder.degLex.isLowerSet_standardExponents I) hn)

end Pine71.Trace.Footprint
end
end UnitSurfaceSquare

section UnitSurfaceTight
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}


theorem shrink_four {n : ℕ} (h : I ≤ P)
    (hc : affineHilbertFunction P n < affineHilbertFunction I n) :
    ∃ g : MvPolynomial (Fin 4) E, g ∈ P ∧ g ∉ I ∧ g.totalDegree ≤ n := by
  let f := ((Ideal.Quotient.factorₐ E h).toLinearMap.domRestrict
    (quotientDegreeLE I n)).codRestrict (quotientDegreeLE P n) (fun x => by
      obtain ⟨p,hp,hpx⟩ := mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,←hpx]
      exact mk_mem_quotientDegreeLE hp)
  have hn : ¬ Function.Injective f :=
    fun hi => (not_le_of_gt hc) (LinearMap.finrank_le_finrank_of_injective hi)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he,hn⟩ := hn
  obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hx
  refine ⟨g,Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val he),?_,hg⟩
  exact fun hm => hn (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hm))

theorem square_window {a b : ℚ} (ha : 0 < a) (ha' : a ≤ 95700)
    (hb : 40000 ≤ b) (hb' : b ≤ 64000*a) :
    ∃ n c q k j : ℕ, 3*n ≤ k*76 ∧ k+j ≤ 37500 ∧ 0 < c ∧ 4*c+2*q ≤ n ∧
      2*((c:ℚ)-1) < a ∧ (n:ℚ)*a < j*b ∧ (n:ℚ)*b+1 < c*((q:ℚ)+1)^2 := by
  let m := ⌈a/2⌉₊
  have hm : a/2 ≤ (m:ℚ) := Nat.le_ceil _
  have hx : 2*((m:ℚ)-1) < a := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ a/2)
    change (m:ℚ) < _ at this
    linarith
  have hu : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hl : m ≤ 47850 := Nat.ceil_le.mpr (by push_cast;linarith)
  by_cases hhi : 1000*a ≤ b
  · refine ⟨912000,m,360000,36000,1300,by decide,by decide,hu,by omega,hx,?_,?_⟩
    · push_cast;linarith
    push_cast;linarith
  let t := min 10000 ⌊1500*b/a⌋₊
  have ht : t ≤ 10000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 1500*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 400 ≤ (t:ℚ) := by
    have hh : (400:ℚ) ≤ 1500*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 400 ≤ 10000) (Nat.le_floor hh))
  have hm' : b+1 < 2*(t:ℚ)*m ∧ b+1 < 2*(t:ℚ)*t := by
    have hh₀ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 10000 ⌊1500*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 10000 := by rw [show t = 10000 from min_eq_left hh];norm_num
      rw [he] at hh₀ ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (1500*b/a))
    rw [show ⌊1500*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  have ht' : 400 ≤ t := by exact_mod_cast hlo
  refine ⟨18*t,min m t,6*t,7200,30000,by omega,by decide,by omega,by omega,?_,?_,?_⟩
  · have hh : (↑(min m t) : ℚ) ≤ m := Nat.cast_le.mpr (min_le_left m t)
    linarith
  · push_cast;linarith
  have hc : b+1 < 2*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  have h₁ := mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)
  have h₂ : (0:ℚ) ≤ (min m t:ℕ) := Nat.cast_nonneg _
  have h₃ : (0:ℚ) ≤ (t:ℚ)*(min m t:ℕ) := by positivity
  linarith only [hlo,h₁,h₂,h₃]

theorem square_tangent [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I)
    (ha : affineDegree I ≤ 95700)
    (hz : 40000 ≤ affineDegree P) (hx : affineDegree P ≤ 64000*affineDegree I)
    (hs : 76 ≤ s) (hv : 76 ≤ v) (hf : 37500 ≤ r) : Tangent D P := by
  obtain ⟨n,c,q,k,j₁,hn,hkj,hc',hn',hm,ht',hspace⟩ :=
    square_window (affineDegree_pos hi.ne_top) ha hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 < (affineHilbertFunction I n:ℚ) := by
    refine hspace.trans_le ?_
    exact_mod_cast Footprint.lower hd hc' hn' hm
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  obtain ⟨L,hg,hg',hdg⟩ := shrink_four hip (Nat.cast_lt.mp (hsmall.trans_lt hlarge))
  have hcost : Tariff B s v L k := by
    have hk : 3*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 3*n ≤ k*v := hn.trans (Nat.mul_le_mul_left k hv)
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    exact (weight_ordinary (k:=3) (fun i : Fin 4 => show i.val ≤ 3 by omega) L).mono (by omega)
  have hh : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht hg' hh (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg)
    (affineDegree_pos hi.ne_top).le) ht'

end Pine71.Trace
end
end UnitSurfaceTight

section UnitQuinticTangent
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem graph_tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 76 ≤ s) (hv : 76 ≤ v) (hf : 37500 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=5500) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Pine71.Trace
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

theorem Trace.graph_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ 37500)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75298)
    (hs : 76 ≤ s) (hv : 76 ≤ v₀) (hs' : s ≤ 548) (hl : l ≤ 22000)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 95700) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 275)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G)
    (hstill : Still (M.differential d) D (646*(r.x-18808)) (M.check d b ι u n r.x)) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  change b.d ≤ 18808 at hb
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  change r.wt b.d < r.surface * (r.x - 18808) at hc'
  generalize hδ : (18808:ℕ) = δ at hc' hb hstill
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  have hlen : 646*t < 2130706433 := by unfold t;omega
  have hw : r.wt b.d ≤ 75298*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  refine ⟨by simpa using hstill 0 (by omega),?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.graph_tangent_small hc hz hs hv (by decide) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ 64000*affineDegree G
  · exact h.square_tangent hc hp hd hle ht hgd
      (le_of_not_ge hz) hmid hs hv (by decide)
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ 646*t*64000 := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
  calc
    _ ≤ ((646*t*64000:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = ((646*t:ℕ):ℚ)*(64000*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)

end Pine71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem Trace.graph_closed (h : Trace B₀ D T j₀ l s v₀ 37500)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hlaw : R ∈ D) (hsep : pderiv 3 R ∉ D)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hsp : (scalarMotion d R).Small B₀.T 235)
    (htan : Tangent ((scalarMotion d R).differential d) D)
    (hsing : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (haux : ∃ S ∈ D, active S 2 ∧ ∀ z ∈ T, eval (j₀ z) (pderiv 2 S) ≠ 0)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 22000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0) :
    False := by
  have hl' := h.speeds.pos
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    have h₀ : φ (pderiv 3 R) ≠ 0 := hsep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD (by rw [Pine71.scalar_rate,map_mul])
  have hm : ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
    intro a ha'
    have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr ha'
    have he (z : K) (hz : z ∈ T) : j₀ z 0 = a := by
      have h' := h.sites z hz _ hx
      rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
    have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hjet.values hz hy
      ((he z hz).trans (he y hy).symm)
    refine h.excess (load_unit h.dim_eq ?_)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show T.card*l ≤ 37500 from
      (Nat.mul_le_mul_right l ht).trans (by omega))
  obtain ⟨hd',hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=b) hjet.constant hjet.unit
    hjet.char hjet.fresh hm (by omega : b.d < r.x) (by omega : 2*r.x ≤ n)
    (RingHom.mem_ker.mp hsing)
  let g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x :=
    ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hjet rfl hreg hs h.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 1 (4*L) := by
    refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
      (fun i hi' => by rw [hi];omega) (by decide : 0 < 235) hlaw hR hcut h.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t := by
    obtain ⟨S,hS,hA,hV⟩ := haux
    refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm' := hg.mass h.prime h.dim_eq (by decide) he hu
    (b:=45*L) (by
      norm_num [Nat.factorial]
      linarith only [hp])
  apply h.excess
  refine cap_mono hm' (fun _ => le_rfl) ?_
  obtain ⟨w,hw⟩ := h3
  have hw' : 0 < w := by omega
  have hbase' : L * (w:ℚ)^1 ≤ coeff (B₀.chart E) (RingHom.ker φ) 1 := by
    apply Box.grow_coeff hw' _ _ h.dim_eq
    · exact fun i => (Nat.mul_le_mul_right _ (show w ≤ l*v₀ from
        (show w ≤ l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
    intro i
    rw [hi,mul_comm]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rw [←hw]
    exact (Nat.le_mul_of_pos_right l hv).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
  rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
  push_cast
  linarith only [show 0 < L*(w:ℚ) by positivity]

end Pine71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

theorem Trace.graph_absurd [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 76 ≤ s) (hv : 76 ≤ v₀) (hs' : s ≤ 548)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 95700)
    {M : Motion E Coord} (h₀ : M.value = 0)
    (ht : Tangent (M.differential d) G)
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hm : ∀ z ∈ T, M.Regular d (j₀ z))
    (hM : Normal d M) (hcros : Parallel d G M (scalarMotion d R))
    (hsp : (scalarMotion d R).Small B₀.T 235)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 275)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hV : V ∉ Ideal.span {U}) (hV' : V ∈ G)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V)
    (hL : ∀ z ∈ T, eval (j₀ z) L ≠ 0)
    (haux : ∃ S ∈ G, active S 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 S) ≠ 0)
    (hsep : ∀ J : Ideal (MvPolynomial Coord E), J.IsPrime → dim J = 2 → R ∈ J →
      pderiv 3 R ∉ J → Tangent ((scalarMotion d R).differential d) J →
      U ∈ J → V ∈ J → L ∉ J → J ≤ G)
    (hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G)
    (hle : G ≤ D) (h : Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500)
    (hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G)
    (hstill : Still (M.differential d) D (646*(r.x-18808))
      (M.check d b ι (ν Polynomial.X) n r.x)) :
    False := by
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 3)
  have hex := h.excess
  have hdim := h.dim_eq
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hz := h.sites y hy
  have hrd : pderiv 3 R ∉ D := by
    intro h'
    have hu : eval (j₀ y) (pderiv 3 R * pderiv 3 R) ≠ 0 := (hreg y (hY hy)).unit
    rw [map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
    exact hu rfl
  have hld : L ∉ D := fun h' => hL _ (hY hy) (by rw [←aeval_eq_eval];exact hz _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  have hmD : M.D ∉ D := fun h' => (hm y (hY hy)).unit (by rw [←aeval_eq_eval];exact hz _ h')
  have hsD : (scalarMotion d R).D ∉ D := fun h' => (hreg' y hy).unit (by rw [←aeval_eq_eval];exact hz _ h')
  obtain ⟨hc,hc'⟩ := h.graph_long hj h₀ (fun z hz => hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
    ht hU hU' hU'' hdeg hR hR' hnc hstill
  obtain ⟨Z₀,hZ,hZ',hZ''⟩ := haux
  have htD := hcros.tangent h.prime hle hmD hc'
  obtain ⟨hb₀,hx,_⟩ := hr.bounds
  have hcD := (hcros.check h.prime hle hmD hsD hc' hM (Pine71.scalar_rate d R)
    (show M.value = (scalarMotion d R).value from h₀)
    hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
  refine h.graph_closed hj (hle hR) hrd hreg' hsp htD hcD
    ⟨Z₀,hle hZ,hZ',fun z hz => hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck' hjt
  have hju := hgen _ (hle hU') hUk
  have hjv := hgen _ (hle hV') hVk
  have hjdim := prime_second hU hju hV hjv
  by_contra! hdim'
  have hjg := hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h' => hrd (hjd h'))
    hjt hju hjv (fun h' => hld (hjd h'))
  exact hcheck (hjg hcheck')

end Pine71
end


/- Tangency at the lower surface threshold for the derivative graph. A
   degree-210 split lets us use 10000 derivative steps on both branches. -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}


variable {H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Heavy.graph_scalar_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hc : Controlled B D T j s v)
    (hp : 10000 < p) (hr : 22000 ≤ m)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 275)
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 348 ∧ ∀ z ∈ T, eval (j z) F = 0) :
    Tangent D P := by
  have ht := h.impose hs hc (F:=H) (n:=10000)
    (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz H hH) (by omega)
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 210
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 210 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=10000) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 275 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 348 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]


theorem Heavy.graph_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 10000 < p)
    (hr : 22000 ≤ m)
    {M : Motion E Coord} (hQ : Law Q 3 b w)
    (h₁ : M.Small B.S s) (h₂ : M.Small B.T v) (hx : ∀ z ∈ T, M.Regular d (j z))
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 275)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 275)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 348 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent (M.differential d) P := by
  refine h.graph_scalar_tangent hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
    (hQ.ordinary.trans bmax) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Pine71
end
end


/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 22000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis GraphCut of JetData.graph_reduced.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

theorem PolyBox.graph_short (h : PolyBox k w₀ R)
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 275) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 275 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,1100,1150000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (275*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.graph_short (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 275) :
    ShortEq k S := (h.polyBox hd hR).graph_short hw (h.total ht)

end Pine71
end

section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure GraphStable (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) 22000
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 235
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

theorem GraphStable.reconstruct (h : GraphStable P T basis ι u d j n r B l s v Q)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ 22000) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (scalarMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 3 Q) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (22000:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Pine71
end
end GraphGuardProof

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem graph_scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 22000 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    100000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (22000:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (900000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*22000*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 900000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem GraphStable.closed (h : GraphStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 76 ≤ v₀) (hl : l ≤ 22000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht : 22000 ≤ 22000 := by decide
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*(235:ℚ)*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide : 0 < 235) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=100000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hv' : (76:ℚ)*L ≤ v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith only [hp,hv'])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply graph_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Pine71
end

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

theorem graph_separate [Infinite E] [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 2) (hm : R ∈ P) (hr : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (he : Speeds B l s v) (hs : 76 ≤ s) (hmax : s ≤ 548) (hv : 76 ≤ v)
    (hq : Prime Q) (ha : 3 ∈ Q.vars) (hl : Law Q 3 b w)
    (hb : 188 ≤ s) (hb' : b ≤ 275) (hw : w ≤ 120) (hwv : 76 ≤ v)
    (hF : F ∉ Ideal.span {Q}) (hF' : F.totalDegree ≤ 348) (hfw : WeightCap Fin.val 151 F)
    (hqp : Q ∈ P) (hfp : F ∈ P) :
    ∃ L ∉ P, Tariff B s v L 159 ∧
      (∃ g ∈ P, active g 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 g) ≠ 0) ∧
      ∀ J : Ideal (MvPolynomial Coord E),
      J.IsPrime → dim J = 2 → R ∈ J → pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q ∈ J → F ∈ J → L ∉ J → J ≤ P := by
  have hu : 0 < Q.degreeOf (Fin.last 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn := exact_elim hq hu hF
  have pd := Projection.base_dim hp hd hm hr
  have pp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩ := remove pp pd hn
  have hq' : WeightCap Fin.val w Q := hl.index
  have h₁ := order_cap hq'
  have h₂ := order_cap hfw
  change (roll E 3 Q).natDegree * 3 ≤ w at h₁
  change (roll E 3 F).natDegree * 3 ≤ 151 at h₂
  have hfull : Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 159 := by
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 50 by omega)
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 50 by omega)
      omega
  have hm' : (roll E 3 Q).resultant (roll E 3 F) ∈ Projection.base P := eliminate hqp hu hfp
  obtain ⟨a,heq⟩ := hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha' : Projection.lower E a ∈ P := (pp.mem_or_mem hm').resolve_left hL'
  have hne : Projection.lower E a ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne' : Projection.lower E L ≠ 0 := fun h => hL' (show Projection.lower E L ∈ P by
    rw [h];exact Ideal.zero_mem _)
  have H := hfull.first
  have K := hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd' := total_of_cap H
  have hw' : weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a) ≤ 159*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩ := Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by omega)
  refine ⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj : (Projection.base J).IsPrime := Ideal.comap_isPrime _ _
  have heq' := hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Pine71.Shadow
end
end UnitQuinticTangent
end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

section UnitQuinticPick
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


abbrev tranche (k : Type) [Field k] (i : ℕ) :=
  Bevel.stock k (deg i) (wt i) (third i) (lastTwo i) (cap i) 132102 (ceiling i)

abbrev Inputs (k : Type) [Field k] := ∀ i : Fin 6, ↥(tranche k i)

theorem surplus :
    (∑ i ∈ range 6,size i) = 262144*(∑ i ∈ range 6,total i) + 7794613500 := by
  simp only [sum_range_succ,sum_range_zero,layer0.1,layer1.1,layer2.1,layer3.1,layer4.1,
    layer5.1,layer0.2,layer1.2,layer2.2,layer3.2,layer4.2,layer5.2]
  decide

theorem dimension (k : Type) [Field k] :
    finrank k (Inputs k) = ∑ i ∈ range 6,size i := by
  letI : ∀ i : Fin 6,Module.Free k ↥(tranche k i) := fun i => Module.Free.of_divisionRing k ↥(tranche k i)
  letI : ∀ i : Fin 6,Module.Finite k ↥(tranche k i) := fun _ => inferInstance
  unfold Inputs
  rw [Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range size]
  exact sum_congr rfl fun i _ => Bevel.stock_dim ..

def send (α β : k) : Inputs k →ₗ[k] Output α :=
  ∑ i : Fin 6, (descend α i 0).comp ((channel α β (level 0)).comp
      ((tranche k i).subtype.comp (LinearMap.proj i)))

theorem send_val (α β : k) (v : Inputs k) (y : Form k) :
    send α β v y = project α 102 (∑ i : Fin 6,
      (xx 3+lineX α*y)^i.val*tube α β (v i).val) := by
  rw [send,LinearMap.sum_apply,Finset.sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  change liftJet α i 0 (tube α β (v i).val) y = _
  rw [liftJet_val,pow_zero,one_mul,Nat.sub_zero]

theorem sent (α β : k) :
    (⊤ : Submodule k (Inputs k)).map (send α β) ≤ pool α := by
  rintro _ ⟨v,_,rfl⟩
  rw [send,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact cover α i 0 i.isLt (Nat.zero_le _)
    (Bevel.area_le α β _ _ _ _ _ _ ⟨(v i).val,Bevel.stock_le (v i).property,rfl⟩)

theorem sent_bound (α β : k) :
    finrank k ↥((⊤ : Submodule k (Inputs k)).map (send α β)) ≤ ∑ i ∈ range 6,total i :=
  (Submodule.finrank_mono (sent α β)).trans (pool_bound _)

theorem interpolate {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ V : Fin 6 → Form k, (∀ i : Fin 6,V i ∈ tranche k i) ∧ (∃ i,V i ≠ 0) ∧
      ∀ a (y : Form k), lineX (pin a)^102 ∣ ∑ i : Fin 6,
        (xx 3+lineX (pin a)*y)^i.val * tube (pin a) (msg a) (V i) := by
  by_contra he
  have hk (v : Inputs k) (_ : v ∈ (⊤ : Submodule k (Inputs k)))
      (hv : ∀ a,send (pin a) (msg a) v = 0) : v ∈ (⊥ : Submodule k (Inputs k)) := by
    refine (Submodule.mem_bot k).mpr ?_
    by_contra h₀
    apply he
    refine ⟨fun i => (v i).val,fun i => (v i).property,?_,?_⟩
    · by_contra! h
      exact h₀ (funext fun i => Subtype.ext (h i))
    intro a y
    have H := congrFun (hv a) y
    rwa [send_val,Pi.zero_apply,project_zero] at H
  let : ∀ a : ι, Module k (Output (pin a)) := fun a => inferInstanceAs (Module k (Output (pin a)))
  have H := simultaneous (k:=k) (M:=Inputs k) (V:=⊤) (W:=⊥) (I:=ι)
    (P:=fun a => Output (pin a)) (fun a => send (pin a) (msg a)) hk
  rw [finrank_bot,Nat.add_zero,finrank_top,dimension,surplus] at H
  have ht := H.trans (sum_le_sum (fun a _ => sent_bound (pin a) (msg a)))
  rw [sum_const,card_univ,hn,smul_eq_mul] at ht
  omega

end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticPick

section UnitQuinticProof
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open ProximityPrize.Benchmark Koala73.Protocol Fourth
variable {fam : Family} {ρ : K →+* k} {z : K}
variable {P : Polynomial k} {V : Fin 6 → Form k}
variable [CharP k 2130706433]

def evaluate (P : Polynomial k) (V : Fin 6 → Form k) :=
  ∑ i : Fin 6, (-Fourth.last P)^i.val * 24^(5-i.val) * eval (state P) (V i)

theorem read_five (hp : P.eval α = β)
    (hF : ∀ y : Form k, lineX α^102 ∣ ∑ i : Fin 6,
       (xx 3+lineX α*y)^i.val*tube α β (V i)) :
    localX α^102 ∣ evaluate P V := by
  subst β
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ :=
    (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
  have ht (U : Form k) : eval y (tube α (P.eval α) U) = eval (state P) U := by
    induction U using MvPolynomial.induction_on with
    | C p => rw [tube_C,eval_C,eval_C]
    | add U V h k => rw [map_add,map_add,map_add,h,k]
    | mul_X U i ih =>
      rw [map_mul,map_mul,map_mul,ih,tube_X,eval_X]
      congr 1
      fin_cases i <;> simp [lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
  have h := higher α P
  rw [defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
  have he : localX α ∣ 24*y 3 + Fourth.last P := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α ≠ 0 from Polynomial.X_sub_C_ne_zero α))).mp
    convert h using 1
    ring
  obtain ⟨z,hz⟩ := he
  let w := Polynomial.C (24:k)⁻¹
  have hn : (24:k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
  have hw : 24*w=1 := by
    rw [show w = Polynomial.C (24:k)⁻¹ by rfl,←map_ofNat (Polynomial.C (R:=k)),←map_mul,
      mul_inv_cancel₀ hn,map_one]
  let r := -(w*z)
  have hs : -(Fourth.last P) = 24 * (y 3 + localX α*r) := by
    change -Fourth.last P = 24 * (y 3 + localX α * -(w*z))
    calc
      _ = 24*y 3 - localX α*z := by rw [←hz];ring
      _ = 24*y 3 - localX α*(24*w)*z := by rw [hw,mul_one]
      _ = _ := by ring
  have hy := map_dvd (eval y) (hF (cc r))
  rw [map_pow,lineX,eval_C,map_sum] at hy
  convert dvd_mul_of_dvd_right hy ((24:Polynomial k)^5) using 1
  unfold evaluate
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hs,map_mul,map_pow,map_add,eval_X,map_mul,eval_C,eval_C,ht,mul_pow]
  conv_rhs => lhs;rw [show 5=i.val+(5-i.val) by omega,pow_add]
  ring

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (hV : ∀ i : Fin 6,altitude 132102 (V i) < ceiling i)
    (h : ∀ a (y : Form k), lineX (grid ρ a)^102 ∣ ∑ i : Fin 6,
        (xx 3+lineX (grid ρ a)*y)^i.val * tube (grid ρ a) (word ρ fam a) (V i))
    {z : K} (hz : z ∈ fam.labels) : evaluate ((fam.g z).map ρ) V = 0 := by
  let P := (fam.g z).map ρ
  have hd : P.natDegree ≤ 132102 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (-(Fourth.last P)).natDegree ≤ 132102 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
  by_contra ht
  obtain ⟨s,hs,hq⟩ := chosen ρ fam hz
  have hb := roots_bound (J:=s) (μ:=fun _ => 102) (grid_inj ρ) ht
    (fun i hi => read_five (hq i hi) (h i))
  rw [sum_const,hs,smul_eq_mul] at hb
  have ha : (evaluate P V).natDegree ≤ 102*178315-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    have h₀ : (24:Polynomial k).natDegree ≤ 0 := by
      rw [←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
    refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_pow_le_of_le i.val he)
        (Polynomial.natDegree_pow_le_of_le (5-i.val) h₀))) (read_degree hd (V i))).trans ?_)
    have hi := hV i
    unfold ceiling at hi
    omega
  exact absurd (hb.trans ha) (by decide)

structure Result (ρ : K →+* k) (fam : Family) (V : Fin 6 → Form k) : Prop where
  live : ∃ i,V i ≠ 0
  bounds : ∀ i : Fin 6, (V i).totalDegree ≤ deg i ∧ Raw.index (V i) ≤ wt i
  heights : ∀ i : Fin 6, altitude 132102 (V i) < ceiling i
  hits : ∀ z ∈ fam.labels, evaluate ((fam.g z).map ρ) V = 0

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102) :
    ∃ V, Result ρ fam V := by
  obtain ⟨V,hV,ne,hit⟩ := interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
  have hc (i : Fin 6) : 0 < ceiling i := by unfold ceiling;omega
  have hv (i : Fin 6) := (Bevel.stock_iff (hc i)).mp (hV i)
  have heights (i : Fin 6) := (hv i).2
  refine ⟨V,ne,?_,heights,fun _ hz => vanishing ρ fam fit heights hit hz⟩
  intro i
  refine full_box.mp (mem_box.mpr fun x hx => ?_)
  obtain ⟨ha,hw,hd,_⟩ := Bevel.tile.mp (Bevel.member.mp (hv i).1 x hx)
  refine entry.mpr ⟨ha,hw,hd.trans ?_⟩
  unfold third wt
  omega

end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticProof
end

section
section UnitQuinticRelation
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t c q : ℕ} {B : Box J}

open Koala73.Protocol
variable {T U : Finset K} {y₀ : K → J → E}
  {P : Ideal (Poly E)} {price : ℚ} {w₀ b₀ : ℕ}
  {V : ℕ → Poly E}


structure Extra (d : Derivation ℤ E E) (y₀ : K → J → E) (T : Finset K)
    (V : ℕ → Poly E) (W₀ : ℕ := 61) : Prop where
  live : ∃ i : ℕ, 0 < i ∧ i < 6 ∧ V i ≠ 0
  ordinary : ∀ i < 6, (V i).totalDegree ≤ 137
  index : ∀ i < 6, WeightCap Fin.val (W₀-3*i) (V i)
  value : ∀ z ∈ T, (∑ i ∈ range 6, (-d (y₀ z 3))^i * eval (y₀ z) (V i)) = 0

def Budget (B : Box J) (l s v c : ℕ) (d : Derivation ℤ E E) (y₀ : K → J → E)
    (T : Finset K) : Prop :=
  270 ≤ c ∨ (68500 ≤ c*s ∧ ∃ W₀, 61 ≤ W₀ ∧ 500*W₀ ≤ c*v ∧ ∃ V, Extra d y₀ T V W₀)

theorem Budget.sub (h : Budget B l s v c d y₀ T) (hu : U ⊆ T) :
    Budget B l s v c d y₀ U := by
  rcases h with ha|⟨hs,W₀,hw,hv,V,hV⟩
  · exact Or.inl ha
  exact Or.inr ⟨hs,W₀,hw,hv,V,hV.live,hV.ordinary,hV.index,fun z hz => hV.value z (hu hz)⟩

theorem regular_num {x : J → E} (h : (mover d R).Regular d x) :
    eval x (num d R) = (-d (x 3))*eval x (sep R) := by
  have hn := h.unit
  change eval x (sep R*sep R) ≠ 0 at hn
  rw [map_mul] at hn
  have hv := h.velocity 3
  change eval x (sep R*field d R 3) = eval x (sep R*sep R) * d (x 3) at hv
  simp only [field,after,lt_self_iff_false,dite_false,ite_true,mul_zero,zero_sub,map_mul,map_neg] at hv
  have hh := mul_left_cancel₀ (left_ne_zero_of_mul hn) (by
    rw [←mul_assoc]
    exact hv : eval x (sep R) * -eval x (num d R) =
      eval x (sep R) * (eval x (sep R) * d (x 3)))
  rw [neg_mul,mul_comm (d (x 3)),←hh,neg_neg]

theorem vanish {W₀ : ℕ} (h : Extra d y₀ T V W₀)
    (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 6000 ≤ m) (hs : s ≤ 548)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime] :
    (∑ i ∈ range 6,pole Q ^ i * up Q (V i)) = 0 := by
  let G := fun i : ℕ => num d R ^ i * sep R ^ (5-i) * V i
  have hd : (num d R).totalDegree ≤ 275 := (total_of_cap (hz.num_bounds d).1).trans (by omega)
  have hd' : (sep R).totalDegree ≤ 275 := (total_of_cap hz.sep_bounds.1).trans (by omega)
  have hx : (∑ i ∈ range 6,G i).totalDegree ≤ 1512 := by
    refine totalDegree_finsetSum_le fun i hi => ?_
    have hi' := mem_range.mp hi
    have hu := h.ordinary i hi'
    have h₁ := (totalDegree_pow (num d R) i).trans (Nat.mul_le_mul_left i hd)
    have h₂ := (totalDegree_pow (sep R) (5-i)).trans (Nat.mul_le_mul_left _ hd')
    unfold G
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add h₁ h₂)) hu).trans
      (by omega))
  have hg : (∑ i ∈ range 6,G i) ∈ base Q := by
    apply hh.contains (he.ordinary_charge _) (t:=1) (by decide) (by omega)
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sum]
    convert congrArg (fun t => t * eval (y₀ z) (sep R)^5) (h.value z hz) |>.trans (zero_mul _) using 1
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hu := mem_range.mp hi
    simp only [G,map_mul,map_pow,regular_num (hreg z hz),mul_pow]
    conv_rhs => rhs;rw [show 5=i+(5-i) by omega,pow_add]
    ring
  have hp : up Q (∑ i ∈ range 6,G i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
  apply mul_left_cancel₀ (pow_ne_zero 5 hr.nonzero)
  rw [mul_zero,mul_sum,←hp]
  simp only [up,map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hu := mem_range.mp hi
  change _ = up Q (num d R ^ i * sep R ^ (5-i) * V i)
  have ht : up Q (num d R ^ i * sep R ^ (5-i) * V i) =
      up Q (num d R)^i * up Q (sep R)^(5-i) * up Q (V i) := by simp only [up,map_mul,map_pow]
  rw [ht,←hr.graph,mul_pow]
  change up Q (sep R)^5 * (pole Q ^ i * up Q (V i)) = _
  conv_lhs => lhs;rw [show 5=i+(5-i) by omega,pow_add]
  ring

theorem reduce_sum {f : ℕ → Ext E ⧸ Q}
    (hh : ∀ i < 6,f i ∈ level B l Q c) (hl : ∃ i < 6,f i ≠ 0)
    (h : (∑ i ∈ range 6,pole Q ^ i * f i) = 0) : Relation B l Q c := by
  let L := (range 6).filter (fun i => f i ≠ 0)
  obtain ⟨i,hi,hl⟩ := hl
  have hn : L.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hl⟩⟩
  let q := L.max' hn
  obtain ⟨hq,hne⟩ := mem_filter.mp (max'_mem L hn)
  change f q ≠ 0 at hne
  have hq' : q < 6 := mem_range.mp hq
  have hs : (∑ i ∈ range (q+1),pole Q ^ i * f i) = 0 := by
    rw [←h]
    apply sum_subset (range_mono (by omega))
    intro j hj hqj
    have h₀ : f j = 0 := by
      by_contra hb
      exact hqj (mem_range.mpr (Nat.lt_succ_of_le (le_max' L j (mem_filter.mpr ⟨hj,hb⟩))))
    rw [h₀,mul_zero]
  rw [sum_range_succ] at hs
  have hq₀ : 0 < q := by
    by_contra! h
    rw [show q=0 by omega] at hs hne
    exact hne (by simpa using hs)
  refine ⟨q,hq₀,by omega,f q,hh q hq',hne,fun j => -f j,
    fun j hj => Submodule.neg_mem _ (hh j (by omega)),?_⟩
  refine (eq_neg_of_add_eq_zero_left ((add_comm ..).trans hs)).trans ?_
  rw [←sum_neg_distrib]
  exact sum_congr rfl fun j _ => (mul_neg (pole Q ^ j) (f j)).symm

end Pine71.Pole
end
end UnitQuinticRelation

section UnitQuinticBudget
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t c q : ℕ} {B : Box J}

open Koala73.Protocol
variable {T U : Finset K} {y₀ : K → J → E}
  {P : Ideal (Poly E)} {price : ℚ} {w₀ b₀ : ℕ}
  {V : ℕ → Poly E}


variable {W₀ : ℕ}

theorem low_index (hw₀ : 61 ≤ W₀) {i : J} (h : active F i) (hw : WeightCap Fin.val (W₀-3) F) :
    WeightCap Fin.val (W₀-4+i.val) F := by
  by_cases hu : i=0
  · subst i
    intro a ha
    rw [Finsupp.weight_eq_sum]
    have he (j : J) : a j • j.val = 0 := by
      by_cases hj : a j = 0
      · simp [hj]
      have h' := h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
      simp [show j=0 by omega]
    exact (sum_eq_zero fun j _ => he j).le.trans (Nat.zero_le _)
  exact hw.mono (by omega)

theorem low_driver [CharP E 2130706433] (hw₀ : 61 ≤ W₀) (h : Extra d y₀ T V W₀)
    (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 6000 ≤ m) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : ∀ i < 6, up Q (V i) = 0) :
    ∃ F, Law F 3 137 (W₀-1) ∧ F ∈ base Q ∧ pderiv 3 F ∉ base Q := by
  obtain ⟨i,hi,hi',hv⟩ := h.live
  have h₀ : V i ∈ base Q := show inc E (V i) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp (hz i hi')
  have hn := has_variable hh.prime.ne_top h₀ hv
  let a := (V i).vars.max' hn
  have ha : a ∈ (V i).vars := max'_mem _ _
  have hx : active (V i) a := fun _ h => le_max' _ _ h
  have hlaw : Law (V i) a 137 (W₀-4+a.val) :=
    ⟨h.ordinary i hi',low_index hw₀ hx ((h.index i hi').mono (by omega)),hx⟩
  obtain ⟨G,k',t,hG,_,h₁,h₂,h₃,h₄⟩ :=
    hlaw.trace ha (Derived.base (d:=d) (H:=V i)) (by decide : 137 < 2130706433) hh.prime.ne_top h₀
  obtain ⟨F,z,hF,hF',_,hmem,hunk⟩ := hh.prolonged he hj (by omega) hG h₂ h₃ h₄
  exact ⟨F,⟨hF.ordinary,hF.index.mono (by omega),hF.upper⟩,hmem,hunk⟩

theorem second_relation (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 6000 ≤ m) (hs : s ≤ 548) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime]
    (hs' : 68500 ≤ c*s) (hw₀ : 61 ≤ W₀) (hv' : 500*W₀ ≤ c*v)
    (hf : Law F 3 137 (W₀-1)) (hf' : F ∈ base Q) (hp : pderiv 3 F ∉ base Q) :
    Relation B l Q c := by
  have ho : WeightCap (fun _ => 1) 137 F := WeightCap.of_total hf.ordinary
  have hx : WeightCap (fun _ => 1) 137 (shift3 d F) :=
    dr_cap (n:=137) (c:=0) d _ _ WeightCap.one (after_one 3) ho
  have hy : WeightCap Fin.val W₀ (shift3 d F) := by
    rw [show W₀ = W₀-1+1 by omega]
    exact dr_cap (n:=W₀-1) (c:=1) d _ _
      (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) hf.index
  have h₀ : up Q (pderiv 3 F) ∈ level B l Q c :=
    level_of_cap he (ho.pd 3) (hf.index.pd 3) (by omega) (by omega)
  have h₁ : up Q (shift3 d F) ∈ level B l Q c :=
    level_of_cap he hx hy hs' hv'
  refine simple_relation h₀ h₁ (fun e => hp (show inc E (pderiv 3 F) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp e)) ?_
  have hd : (num d R).totalDegree ≤ 275 := (total_of_cap (hz.num_bounds d).1).trans (by omega)
  have hd' : (sep R).totalDegree ≤ 275 := (total_of_cap hz.sep_bounds.1).trans (by omega)
  let H := num d R * pderiv 3 F - sep R * shift3 d F
  have hb : H.totalDegree ≤ 412 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add hd (total_of_cap (ho.pd 3))).trans (by omega))
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hd' (total_of_cap hx))
  have hg : H ∈ base Q := by
    apply hh.contains (he.ordinary_charge _) (t:=1) (by decide) (by omega)
    intro z ht
    have hu := (hj z ht).trimmed
    rw [freeze_full] at hu
    have hl := Implicit.correction d (after 3) F 3 (y₀ z) hu
      (by rw [←aeval_eq_eval];exact hh.sites z ht F hf')
    rw [show (after 3 3 : Poly E)=0 by simp [after],map_zero,zero_sub] at hl
    rw [thick_one,aeval_eq_eval]
    unfold H
    rw [map_sub,map_mul,map_mul,regular_num (hreg z ht),hl]
    ring
  have ht : up Q (num d R) * up Q (pderiv 3 F) =
      up Q (sep R) * up Q (shift3 d F) := by
    have h' : up Q H = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
    simpa only [H,up,map_sub,map_mul,sub_eq_zero] using h'
  rw [←hr.graph,mul_comm (pole Q),mul_assoc] at ht
  exact mul_left_cancel₀ hr.nonzero ht

theorem Budget.relation [CharP E 2130706433] (h : Budget B l s v c d y₀ T)
    (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 6000 ≤ m) (hs : s ≤ 548) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime] :
    Relation B l Q c := by
  rcases h with ha|⟨hs',W₀,hw₀,hv',V,h⟩
  · exact simple_relation (level_mono ha hr.den) (level_mono ha hr.num) hr.nonzero hr.graph
  by_cases hl : ∃ i < 6,up Q (V i) ≠ 0
  · refine reduce_sum ?_ hl (vanish h hh he hm hs hz hreg hr)
    intro i hi
    exact level_of_cap he (WeightCap.of_total (h.ordinary i hi)) (h.index i hi) hs' (by omega)
  push Not at hl
  obtain ⟨F,hF,hm',hp⟩ := low_driver hw₀ h hh he hm hj hl
  exact second_relation hh he hm hs hj hz hreg hr hs' hw₀ hv' hF hm' hp

end Pine71.Pole
end
end UnitQuinticBudget

section UnitQuinticCut
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Pine71.Trace

theorem graph_costs {δ₁ : ℕ} (hδ : 132 ≤ δ₁) {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117790) :
    ((r.c+1:ℚ)/l)*(22000/l) ≤ (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 ∧
    (1464300000+8692100*(δ₁:ℚ))/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(159/l) ≤ (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 ∧
    (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(2/l) ≤ (1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117790 := by exact_mod_cast hc
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  all_goals have hδ' : (132:ℚ) ≤ δ₁ := by exact_mod_cast hδ
  all_goals linarith only [hh,hδ']

end Pine71.Trace
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

/-- Persistence on a curve forced by a cut on the derivative graph. -/
def GraphCut (δ₁ : ℕ) (B₀ : Box Coord) (j₀ : K → Coord → E) (l s v₀ : ℕ)
    (d : Derivation ℤ E E) (b : f.Basis) (ι : K →+* E) (u : E) (n : ℕ) (r : Rate) : Prop :=
  ∀ (R : Pole.Driver E) (G : Ideal (MvPolynomial Coord E)) (T : Finset K),
    Pole.Data R (s/2) ((v₀+1)/2) →
    G.IsPrime → dim G = 2 → Pole.sep R ∉ G →
    (∀ Q, Q.IsPrime → Pole.base Q = G →
      Pole.Room B₀ l Q (Pole.sep R) (Pole.num d R) (Pole.last R) → Pole.Relation B₀ l Q δ₁) →
    (∀ z ∈ T, j₀ z ∈ zeroLocus E G) →
    (∀ z ∈ T, eval (j₀ z) (Pole.sep R) ≠ 0) →
    (∀ z ∈ T, (Pole.mover d R).Regular d (j₀ z)) →
    JetData f ι u d j₀ T 3 n →
    (Pole.mover d R).check d b ι u n r.x ∉ G →
    ¬ Cap (load G T j₀ (fun _ => 1)) 2 (((1464300000+8692100*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
    ∃ D, G ≤ D ∧ Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500 ∧
      Still ((Pole.mover d R).differential d) D (646*(r.x-18808))
        ((Pole.mover d R).check d b ι u n r.x)

end Pine71
end


/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.graph_reduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {D A F : Poly E} {R : Driver E} {P Q : Ideal (Ext E)} {g : Ext E}
  {x : J → E} {s v e l i t n N : ℕ} {B : Box J}
  {T : Finset K} {j : K → J → E} {r : Rate}
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E}

theorem graph_load (he : eqn D A ∈ Q) (hd : ∀ z ∈ T, eval (j z) D ≠ 0) :
    load Q T (liftPoint D A ∘ j) (fun _ => 1) = load (base Q) T j (fun _ => 1) := by
  funext n
  unfold load
  refine sum_congr rfl fun z hz => ?_
  rw [Function.comp_apply,local_size he (hd z hz)]

theorem graph_inj (D A : Poly E) (hj : Set.InjOn j (T : Set K)) :
    Set.InjOn (liftPoint D A ∘ j) (T : Set K) := by
  intro z hz y hy h
  exact hj hz hy (funext fun i => congrFun h (some i))

theorem lift_order
    (he : up Q (F^N) = up Q D ^ e * Ideal.Quotient.mk Q g)
    (hv : eval x D ≠ 0) (ht : 0 < t) (hn : 0 < N)
    (hf : F ∈ thick x t) (A : Poly E) :
    g ∈ Q ⊔ thick (liftPoint D A x) (t*N) := by
  let y := liftPoint D A x
  let I := Q ⊔ thick y (t*N)
  have h₁ : inc E (F^N) ∈ I := by
    apply Ideal.mem_sup_right
    apply inc_thick
    change F^N ∈ thick x (t*N)
    rw [thick_eq_pow,pow_mul]
    rw [thick_eq_pow] at hf
    exact Ideal.pow_mem_pow hf _
  have h₂ : inc E D ^ e * g - inc E (F^N) ∈ Q := by
    apply Ideal.Quotient.eq.mp
    rw [map_mul,map_pow]
    exact he.symm
  have h₃ : inc E D ^ e * g ∈ I := by
    have hh := I.add_mem (show inc E D ^ e * g - inc E (F^N) ∈ I from Ideal.mem_sup_left h₂) h₁
    rwa [sub_add_cancel] at hh
  have hv' : eval y (inc E D ^ e) ≠ 0 := by
    rw [map_pow,inc_eval]
    exact pow_ne_zero _ hv
  refine cancel_jet (n:=t*N-1) hv' ?_ h₃
  rw [Nat.sub_add_cancel (by exact Nat.mul_pos ht hn : 1 ≤ t*N)]
  exact le_sup_right

theorem lift_proper (hp : Q.IsPrime) (hf : F ∉ base Q)
    (he : up Q (F^N) = up Q D ^ e * Ideal.Quotient.mk Q g) : g ∉ Q := by
  intro hg
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
  have hz : inc E F ^ N ∈ Q := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  exact hf (hp.mem_of_pow_mem _ hz)

theorem lift_section (he : eqn (sep R) (num d R) ∈ Q)
    (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=76 ∨ 95 ≤ v)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F)
    (ht : 0 < t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
    ∃ g, (chart B hs.pos R).lifts g (n+1) ∧
      (∀ z ∈ T,g ∈ Q ⊔ thick (liftPoint (sep R) (num d R) (j z)) (t*(500*l))) ∧
      ∀ P : Ideal (Ext E), Q ≤ P → P.IsPrime → F ∉ base P → g ∉ P := by
  have he' : up Q (sep R) * pole Q = up Q (num d R) := by
    unfold up pole
    rw [←map_mul]
    exact Ideal.Quotient.eq.mpr he
  obtain ⟨g,hg,hu⟩ := scaled_lift B hs hs' hv (Ideal.Quotient.mk Q) he' hh
  refine ⟨g,hg,fun z hz => lift_order hu (hD z hz) ht (by have := hs.pos;omega)
    (hf z hz) _,?_⟩
  intro P hP hp hF
  apply lift_proper (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
  have h := congrArg (Ideal.Quotient.factor hP) hu
  rw [map_mul,map_pow (Ideal.Quotient.factor hP)] at h
  exact h

theorem cost_surface {δ₁ : ℕ} (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : y ≤ (64013+380*(δ₁:ℚ))*x) :
    (75944/(500*l:ℚ)) * (75298/(500*l:ℚ)) * y ≤ (1464300000+8692100*(δ₁:ℚ))/(l:ℚ)^2*x := by
  field_simp
  linarith only [hx,hy,mul_nonneg (Nat.cast_nonneg (α:=ℚ) δ₁) hx]

theorem cost_curve (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : 251*x ≤ y) :
    37500/(l:ℚ)*x ≤ 75944/(500*l:ℚ)*y := by
  field_simp
  linarith only [hx,hy]

theorem pay_surface (hl : 0 < l) (ht : n+1 ≤ 75298*t) :
    (75944/(500*l:ℚ))*(↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*
      ((75944/(500*l:ℚ))*(75298/(500*l:ℚ))) := by
  have hh : (↑(n+1):ℚ) ≤ 75298*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

theorem pay_curve (hl : 0 < l) (ht : n+1 ≤ 75944*t) :
    (↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*(75944/(500*l:ℚ)) := by
  have hh : (↑(n+1):ℚ) ≤ 75944*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive {δ₁ : ℕ} (hr : Relation B l Q δ₁) (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=76 ∨ 95 ≤ v)
    (h : Room B l Q (sep R) (num d R) (last R)) (hq : Q.IsPrime)
    (he : eqn (sep R) (num d R) ∈ Q)
    (hd : dim (base Q) = 2) (hq' : dim Q = 2)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F) (hne : F ∉ base Q)
    (ht : 0 < t) (ht' : n+1 ≤ 75298*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t)
    (hex : ¬ Cap (load (base Q) T j (fun _ => 1)) 2
      (((1464300000+8692100*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)) :
    ∃ P : Ideal (Ext E), Q ≤ P ∧ P.IsPrime ∧ dim P = 1 ∧
      ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((75944/(500*l:ℚ))*coeff (chart B hs.pos R) P 1) := by
  have hl := hs.pos
  by_contra! H
  have hu : RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
      (fun _ => 1) 1 (75944/(500*l:ℚ)) := H
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
    (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
  rw [graph_load he hD] at hc
  exact hex (cap_mono hc (fun _ => le_rfl) (cost_surface hl (coeff_nonneg hd.le) (h.upper hr hd hq')))

/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=76 ∨ 95 ≤ v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((75944/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
    (hh : Section d R (s/2) ((v+1)/2) e n F) (ht : 0 < t)
    (ht' : n+1 ≤ 75944*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
    F ∈ base Q := by
  by_contra hne
  have hl := hs.pos
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := curve_cut (v:=fun _ => t*(500*l)*1) (graph_inj _ _ hj) hp hd
    (hg₀ Q le_rfl hp hne) (lift_allowed hg) (fun z hz => by simpa using hg' z hz)
  rw [load_scale (w:=fun _ => 1)] at hc
  apply hex
  refine cap_cancel hc (by positivity) ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_curve hl ht') (coeff_nonneg hd.le)

theorem project_trace (hs : Speeds B l s v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((75944/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)) :
    Trace B (base Q) (incident (base Q) T j) j l s v 37500 := by
  have hl := hs.pos
  have hsep : sep R ∉ base Q := by
    intro hz
    have hm : incident Q T (liftPoint (sep R) (num d R) ∘ j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z h
      obtain ⟨hT,hj'⟩ := mem_incident.mp h
      apply hD z hT
      have hv := hj' (inc E (sep R)) hz
      rw [aeval_eq_eval,inc_eval] at hv
      exact hv
    apply hex
    rw [←load_incident Q,hm]
    exact load_unit hd (by rw [card_empty,Nat.cast_zero];positivity)
  have hh := (graph_dimension hp he hsep).trans hd
  have hb : (base Q).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨hb,hh,hs,hj.mono incident_sub,fun z hz => (mem_incident.mp hz).2,?_⟩
  rw [load_incident]
  intro hx
  apply hex
  rw [graph_load he hD]
  exact cap_mono hx (fun _ => le_rfl)
    (cost_curve hl (coeff_nonneg hh.le) (lower hl B R hh hd))

/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem graph_cut {δ₁ : ℕ} (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=76 ∨ 95 ≤ v)
    (hr : r.Valid b.d) (hmax : r.surface ≤ 75298) (hn : 2*r.x ≤ n) :
    GraphCut δ₁ B j l s v d b ι u n r := by
  intro R G T hdata hp hd hsep hrel _hsite hD hreg hj hcheck hex
  obtain ⟨Q,hq,hbase,he⟩ := graph_exists hp hsep (num d R)
  rw [←hbase] at hsep hd hcheck hex
  have hd' := (graph_dimension hq he hsep).symm.trans hd
  have hh := room hs hs' hv hdata hsep he
  have ht : 0 < r.x-18808 := by
    obtain ⟨_,hx,_⟩ := hr.bounds
    omega
  have hcost : r.wt b.d + 1 ≤ 75298*(r.x-18808) :=
    ((show r.wt b.d < r.surface * (r.x - 18808) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
  generalize hδ : (18808:ℕ) = δ at ht hcost ⊢
  have hvan := hj.check hreg rfl b (y:=r.x) hδ (by omega) hn
  obtain ⟨P,hle,hprime,h₁,hheavy⟩ :=
    expensive (hrel Q hq hbase hh) hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
      hcheck ht hcost hvan hex
  have h₀ : eqn (sep R) (num d R) ∈ P := hle he
  refine ⟨base P,?_,project_trace hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
  · rw [←hbase]
    exact Ideal.comap_mono hle
  intro i hi
  apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.persist d b ι u hr hn i) ht (by omega)
  intro z hz
  exact (Tangent.thickened (hreg z hz).velocity _).still (hvan z hz) _ i hi

end Pine71.Pole
end
end UnitQuinticCut

section UnitQuinticSurface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}

def dir (F G : MvPolynomial Coord E) (i : Coord) :=
  if i = 3 then 24 * F else G * after 3 i

def engine (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) : Motion E Coord where
  D := G * G
  R := dr d G (dir F G) G + dr d G (dir F G) G
  v := fun i => G * dir F G i
  value := 0

theorem small (d : Derivation ℤ E E) (hG : WeightCap w a G)
    (hF : WeightCap w (w 3 + b) F) (hab : a ≤ b) (h : a+b ≤ c) (hc : w 0 ≤ c)
    (hw : ∀ i, WeightCap w (w i + (b-a)) (after 3 i : MvPolynomial Coord E)) :
    (engine d F G).Small w c := by
  have hd (i) : WeightCap w (w i + b) (dir F G i) := by
    unfold dir
    split
    · subst i
      simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hF)
    exact (hG.mul (hw i)).mono (by omega)
  have he := dr_cap d G (dir F G) (hG.mono hab) hd hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono h,
    fun i => (hG.mul (hd i)).mono (by omega),hc⟩

theorem regular (h : Aligned d x 3) (hn : eval x G ≠ 0)
    (he : 24 * eval x F = eval x G * d (x 3)) : (engine d F G).Regular d x := by
  have hv (i : Coord) : eval x (dir F G i) = eval x G * d (x i) := by
    unfold dir
    split
    · subst i
      rw [eval_mul,map_ofNat,he]
    rename_i hi
    have hh := h.trimmed i hi
    rw [freeze_full] at hh
    rw [eval_mul,hh]
  refine ⟨?_,?_,?_⟩
  · exact show eval x (G*G) ≠ 0 by rw [map_mul];exact mul_ne_zero hn hn
  · simp only [engine,eval_add,dr_eval d _ _ x hv,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro i
  simp only [engine,eval_mul,hv,mul_assoc]

structure Bounds (F G : MvPolynomial Coord E) : Prop where
  first : WeightCap (fun _ => 1) 222 F
  next : WeightCap Fin.val 96 F
  lead : WeightCap (fun _ => 1) 221 G
  endCap : WeightCap Fin.val 92 G

theorem Bounds.one (h : Bounds F G) (d : Derivation ℤ E E) (hb : 442 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=221) (b:=221) h.lead h.first le_rfl hb (by omega) (after_one 3)

theorem Bounds.idx (h : Bounds F G) (d : Derivation ℤ E E) (hb : 185 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=92) (b:=93) h.endCap (h.next.mono (by decide)) (by decide) hb
    ((show (0:Coord).val ≤ 185 by decide).trans hb) (after_index 3)

theorem Bounds.stream (h : Bounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 442 ≤ s) (hv : 185 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed (h : Bounds F G) (hc : Speeds B l s v) (hs : 442 ≤ s)
    (hv : 185 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem Bounds.curves [CharP E 2130706433] (h : Bounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 442 ≤ s) (hv : 185 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 221 92 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 221 < 2130706433)
      hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
  rw [←load_incident,add_div]
  let S := incident P T j
  have hi : S ⊆ T := incident_sub
  have hz : ∀ z ∈ S, j z ∈ zeroLocus E P := fun _ h => (mem_incident.mp h).2
  apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
  let W := S.filter fun z => eval (j z) G ≠ 0
  have hw : W ⊆ S := filter_subset _ _
  have sub := hj.sub (hw.trans hi) (le_refl 3)
  have hc' := h.stream sub hc hs hv (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => he z (hi (hw hz)))
  refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz' => hz z (hw hz'))
  simpa only [Motion.flow,eval_X,engine] using sub.values


def driver (F G : MvPolynomial Coord E) : Pole.Driver E :=
  ⟨G,fun _ => -(24*F)⟩

theorem driver_mover (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) :
    Pole.mover d (driver F G) = engine d F G := by
  have he : Pole.field d (driver F G) = dir F G := by
    funext i
    by_cases hi : i = 3
    · subst i
      simp [Pole.field,driver,Pole.sep,Pole.num,dir,after]
    simp [Pole.field,driver,Pole.sep,dir,hi]
  simp only [Pole.mover,Pole.vel,he,engine]
  rfl

theorem Bounds.data (h : Bounds F G) (hs : 442 ≤ s) (hv : 185 ≤ v) :
    Pole.Data (driver F G) (s/2) ((v+1)/2) := by
  refine ⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d => ?_⟩
  change WeightCap _ _ (-(24*F)) ∧ WeightCap _ _ (-(24*F))
  rw [← neg_mul]
  have he : -(24:MvPolynomial Coord E) = C (-(24:E)) := by simp [map_ofNat]
  rw [he]
  exact ⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Pine71.Contact.JointSeed.Fourth

namespace Pine71.Pole
open MvPolynomial Koala73.Geometry

theorem mover_normal {E : Type} [Field E] (d : Derivation ℤ E E) (R : Driver E) :
    Normal d (mover d R) := by
  change deriv d R (sep R * sep R) = (sep R * sep R) * (vel d R (sep R) + vel d R (sep R))
  rw [scaled,Derivation.leibniz]
  simp only [smul_eq_mul]
  ring
end Pine71.Pole
end

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
  {φ : MvPolynomial Coord E →+* F} {M N : Motion E Coord}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {s v l n y : ℕ} {a : ℚ} {P Q : Ideal (MvPolynomial Coord E)}

theorem Heavy.graph_parallel (h : Heavy B P T j s v l a 22000) (hs : Speeds B l s v)
    (hu : s ≤ 548) (hM : M.Small B.S s) (hN : N.Small B.S 548)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (hn : ∀ z ∈ T, N.Regular d (j z)) :
    Parallel d P M N := by
  rw [hs.first] at hM hN
  have hh (i : Coord) : N.D * M.v i - M.D * N.v i ∈ P := by
    refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
    · have h₀ := total_of_cap (hN.denom.mul (hM.velocity i))
      have h₁ := total_of_cap (hM.denom.mul (hN.velocity i))
      have h₂ := (totalDegree_sub ..).trans (max_le_max h₀ h₁)
      omega
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
      mul_left_comm,sub_self]
  intro A
  unfold Motion.differential
  rw [dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  rw [← mul_assoc,← mul_assoc,← sub_mul]
  exact Ideal.mul_mem_right _ _ (hh i)

end Pine71
end

set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem Trace.graph_trim [CharP E 2130706433]
    {δ₁ : ℕ} (hδ : 132 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 548)
    (graph : GraphCut δ₁ B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 22000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb' : b₀ ≤ 275) (hw : w₀ ≤ 120)
    {A₀ : Pole.Driver E} (hdata : Pole.Data A₀ (s/2) ((v₀+1)/2))
    (h₁ : (Pole.mover d A₀).Small B₀.S s) (h₂ : (Pole.mover d A₀).Small B₀.T v₀)
    (hm : ∀ z ∈ T, (Pole.mover d A₀).Regular d (j₀ z))
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 348) (hVw : WeightCap Fin.val 151 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    {b₁ : ℕ} (hLaw : Law R 3 b₁ w₁) (hb₁ : b₁ ≤ 275) (ha₁ : w₁ ≤ 120)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 (((1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117790 := by have := hr.tight; omega
  let M := Pole.mover d A₀
  have hM : Normal d M := Pole.mover_normal d A₀
  have h₀ : M.value = 0 := rfl
  have hD (z : K) (hz : z ∈ T) : eval (j₀ z) (Pole.sep A₀) ≠ 0 := by
    intro he'
    apply (hm z hz).unit
    change eval _ (Pole.sep A₀ * Pole.sep A₀) = 0
    rw [map_mul,he',zero_mul]
  have hs₁ : (scalarMotion d R).Small B₀.S 548 := by
    rw [he.first];exact hLaw.first (by decide) (by omega)
  have hs₂ : (scalarMotion d R).Small B₀.T 235 := by
    rw [he.second];exact hLaw.second (by omega)
  have hreg' (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (hjet.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
  have hmem : V ∈ G := hh.contains (he.ordinary_charge V)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hVz z hz))
  have hdeg := hu.ordinary.trans hb'
  have ht := hh.graph_implies_tangent he (p:=2130706433) (by decide) (by decide)
    hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
  have hpar := hh.graph_parallel he (by omega) h₁ hs₁ hm hreg'
  have ht₀ : T.Nonempty := by
    by_contra! h
    apply hh.excess
    apply load_unit hh.dim_eq
    rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨y,hy⟩ := ht₀
  have hmG : M.D ∉ G := fun h' => (hm y hy).unit (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hsG : (scalarMotion d R).D ∉ G := fun h' => (hreg' y hy).unit
    (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hst := hpar.tangent hh.prime (le_refl _) hmG ht
  have hsepD : Pole.sep A₀ ∉ G := fun he' => hD y hy (by rw [←aeval_eq_eval];exact hh.sites y hy _ he')
  have hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G := by
    intro h'
    have hstable : GraphStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R :=
      ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
    exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
      (by intro i;rwa [he.first,mul_one]) he.vertical hRk
      (chart_two hU' hUk hU hV hmem (Or.inl hVk))
  obtain ⟨hb₂,hx,_⟩ := hr.bounds
  have hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G := fun h' =>
    hcheck ((hpar.check hh.prime (le_refl _) hmG hsG ht hM (Pine71.scalar_rate d R)
      (show M.value = (scalarMotion d R).value from h₀)
      hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
  obtain ⟨L,hL,hcost,haux,hsep⟩ := Shadow.graph_separate hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
    hU hi hu hs hb' hw (by omega) hV hVd hVw hU' hmem
  have hgd : affineDegree G ≤ 95700 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 275*348 ≤ 95700)
  have hpd := active_partial (hdeg.trans_lt (by decide : 275 < 2130706433)) hi
  let Y₀ := T.filter (fun z => eval (j₀ z) L ≠ 0)
  have hy : Y₀ ⊆ T := filter_subset _ _
  have hj := hjet.sub hy (le_refl 3)
  have hreg₁ := fun z hz => hreg' z (hy hz)
  refine cap_mono ?_ (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (graph_costs (l:=l) hδ hc).2.1 (coeff_nonneg hh.dim_eq.le))
  refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
    (hcost.allowed he.pos he.horizontal he.vertical) ?_
  by_contra hex
  have hrel (Q : Ideal (MvPolynomial (Option Coord) E)) (hq : Q.IsPrime) (hb : Pole.base Q = G)
      (hr : Pole.Room B₀ l Q (Pole.sep A₀) (Pole.num d A₀) (Pole.last A₀)) :
      Pole.Relation B₀ l Q δ₁ := by
    exact hbudget.relation (by rw [hb];exact hh : Heavy B₀ (Pole.base Q) T j₀ s v₀ l ((r.c+1:ℚ)/l) 22000)
      he (by decide) hs' hjet.aligned hdata hm hr
  obtain ⟨P,hle,htrace,hstill⟩ := graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD hrel
    (fun z hz => hh.sites z (hy hz)) (fun z hz => hD z (hy hz)) (fun z hz => hm z (hy hz)) hj hnc hex
  exact Trace.graph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd
    h₀ ht h₁ h₂ (fun z hz => hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill

end Pine71
end

-- SweepReduced

set_option maxHeartbeats 95700
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

open Contact.JointSeed.Fourth

variable {X₀ Y₀ : MvPolynomial Coord E} {c : ℚ} {w₂ : ℕ}

theorem Heavy.pick_fast [CharP E 2130706433]
    (hh : Heavy B₀ G T j₀ s v₀ l c 22000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 275) (hw' : w₀ ≤ 120)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 442 ≤ s ∧ 185 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 275 ∧ a ≤ 120 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
  have small (R : MvPolynomial Coord E) (b₁ a : ℕ) (hf : Law R 3 b₁ a)
      (hb₁ : b₁ ≤ 275) (ha₁ : a ≤ 120) (hu₁ : 2*(b₁-1) ≤ s) (hv₁ : 2*(a-3)+1 ≤ v₀) (hmem : R ∈ G) (hunk : pderiv 3 R ∉ G)
      (hRk : ShortEq k R) :
      ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 275 ∧ a ≤ 120 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
    refine ⟨Pole.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
      Pole.from_law hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first,Pole.implicit_mover];exact hf.first he.ordinary (by omega)
    · rw [he.second,Pole.implicit_mover];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    rw [Pole.implicit_mover]
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
  · obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
      hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
    exact small R b₀ a hf hb' (by omega) hb (by omega) hmem hunk (hder.graph_short hd hU hu' (hu.ordinary.trans hb'))
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 221 92 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 221 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    exact small R 221 a hf (by decide) (by omega) (by omega) (by omega) hmem hunk
      (hder.graph_short hd hy' hy'' (hlaw.ordinary.trans (by decide)))
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨driver X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.graph_short hd hU hu' (hu.ordinary.trans hb'),hh₁.data hsf hvf,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first,driver_mover];exact hh₁.one d hsf
  · rw [he.second,driver_mover];exact hh₁.idx d hvf
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  rw [driver_mover]
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

theorem JetData.graph_reduced [CharP E 2130706433]
    {δ₁ : ℕ} (hδ : 132 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 548)
    (hu : Law U 3 b₀ w₀) (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 442 ≤ s ∧ 185 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 275) (hw' : w₀ ≤ 120) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 348 ∧ WeightCap Fin.val 151 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117790 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.graph_costs (l:=l) hδ hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(22000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur : RateCap (B₀.chart E) P W₀ j₀ (fun _ => 1) 1 C₀ := by
    rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
    · exact ((hj.curve hu hi (by omega : b₀<2130706433) he (by omega) (by omega) hr
        (by omega) (by omega)).restrict hP)
    exact hh₁.curves (I₀:=P) hj he hsf hvf hy
      (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 ≤ (1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 22000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_fast he hj hs hv hd' hu hi hb' hw' hU hu' hbase
      (mode.imp_right (by
        rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
        exact ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,fun z hz => h₇ z (hW hz)⟩))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 22000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.graph_trim hδ (hbudget.sub (hS.trans hW)) (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    (Pole.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
    hdata h₁ h₂ (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
    hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk

end Pine71
end
end UnitQuinticSurface

section UnitQuinticFirst
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}


section
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {ρ : K →+* k} {A Q : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

theorem Result.bounds (h : Result ρ f A Q) : Bounds (toE A) (toE Q) := by
  refine ⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
  · rw [base_degree];exact h.left.1
  · have hh := h.left.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
  · rw [base_degree];exact h.right.1
  · have hh := h.right.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh

theorem Result.law (h : Result ρ f A Q) (hd : NaturalDeriv k d) :
    ∀ z ∈ f.labels, 24 * eval (jets z) (toE A) = eval (jets z) (toE Q) * d (jets z 3) := by
  intro z hz
  let L := (f.g z).map ρ
  change 24 * eval (point E L) (toE A) = eval (point E L) (toE Q) *
      d (algebraMap (Polynomial k) E (state L 3))
  rw [read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
    ←map_mul,←map_mul]
  exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end Pine71.Contact.JointSeed.Fourth
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem price_fast (mini : Supply f.labels y 348 151 348 (compactRow k f.labels y 348) compactSum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : fastFee b u) (hu : u ≤ 120)
    (hex : ∃ V, Pole.Extra g.d y f.labels V)
    (mode : (b ≤ 222 ∧ u ≤ 96) ∨ ∃ F G q, Bounds F G ∧ G ≠ 0 ∧ PolyBox k q G ∧
      q ≤ 1100000000 ∧ ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3)) :
    T.card ≤ screenPrice b u := by
  obtain ⟨n,c,h₀,hnn,hs₀,hc₀,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.compactAux (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine FastLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (FastsRate b u) (FastvRate u) := ht.speed
  have high : 185 ≤ FastvRate u := by unfold FastvRate;split <;> omega
  have ceiling : u ≤ 96 → 2*(u-3)+1 ≤ FastvRate u := by
    unfold FastvRate;split <;> omega
  replace mode := mode.imp_left (fun h => And.intro (show 2*(b-1) ≤ FastsRate b u by
    unfold FastsRate;omega) (ceiling h.2))
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117790 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (FastsRate b u) (FastvRate u) c g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    exact hc₀.2.2.imp_right fun h => ⟨h.1,61,le_rfl,h.2,hex⟩
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced hc₀.2.1 budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hc₀.1 (Or.inr (by omega)) (by unfold FastsRate;decide)
      (h.toTypeCap.model ht.toRoom).law
      (mode.imp_right (by
        rintro ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,by unfold FastsRate;decide,high,fun z hz => h₅ z (h.inside (hS hz))⟩))
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  rcases mode with ⟨hb,hu'⟩ | ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩
  · exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  exact (hb.curves hj he (by unfold FastsRate;decide) high hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))


theorem price_mid (mini : Supply f.labels y 348 151 348 (compactRow k f.labels y 348) compactSum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : midFee b u) (hu : u ≤ 80)
    (hex : (∃ V, Pole.Extra g.d y f.labels V) ∨ (b ≤ 137 ∧ u ≤ 61))
 :
    T.card ≤ screenPrice b u := by
  obtain ⟨n,c,h₀,hnn,hs₀,hc₀,hsmall,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.compactAux (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine MidLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (MidsRate b u) (MidvRate u) := ht.speed
  have high : MidvRate u = 76 ∨ 95 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hu' : 2*(u-3)+1 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hb : 2*(b-1) ≤ MidsRate b u := by unfold MidsRate;omega
  have hb' : MidsRate b u ≤ 548 := by
    have := h.small
    unfold MidsRate MidvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117790 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (MidsRate b u) (MidvRate u) c g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    rcases hex with hex|⟨ha,hb⟩
    · exact hc₀.2.2.imp_right fun h => ⟨h.1,61,le_rfl,h.2,hex⟩
    exact Or.inl (hsmall ha hb)
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced hc₀.2.1 budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hc₀.1 high hb'
      (h.toTypeCap.model ht.toRoom).law
      (Or.inl ⟨hb,hu'⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Pine71.Layers
end

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests

/-- The extra allowance on large orders can only be used after paying
the fixed charge. The cap bounds every other factor in this case. -/
theorem charge_add {a b x y z : ℕ} (h : x+y ≤ z) :
    charge15 a x + charge15 b y ≤ charge15 (a+b) z := by
  have cap (a x : ℕ) : charge15 a x ≤ 2285*x := by unfold charge15;omega
  have hx := cap a x
  have hy := cap b y
  unfold charge15 at *
  omega

theorem credit_add (hF : F ≠ 0) (hG : G ≠ 0) :
    screenPrice F.totalDegree (index F) + screenPrice G.totalDegree (index G) ≤
    screenPrice (F*G).totalDegree (index (F*G)) := by
  rw [totalDegree_mul_of_isDomain hF hG, index_mul hF hG]
  have h₀ := index_le_degree F
  have h₁ := index_le_degree G
  unfold screenPrice
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have he : enlarged F.totalDegree (index F) + enlarged G.totalDegree (index G) ≤
      enlarged (F.totalDegree+G.totalDegree) (index F+index G) := by
    unfold enlarged
    omega
  exact charge_add he

theorem spread_fast (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ screenPrice H.totalDegree (index H)) :
    (locus y T R).card ≤ R.totalDegree + screenPrice R.totalDegree (index R) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + screenPrice H.totalDegree (index H) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul]
    have h₃ := credit_add hp.ne_zero hF
    have h₄ := totalDegree_mul_of_isDomain hp.ne_zero hF
    exact (card_union_le ..).trans (by omega)

end Pine71.Raw
end
end UnitQuinticFirst

section UnitQuinticStarter
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


namespace JointSeed.Quintic

def convertField (E : Type) [Field E] [Algebra (Polynomial k) E]
    (V : Fin 6 → Form k) (i : ℕ) : MvPolynomial Coord E :=
  if hi : i < 6 then MvPolynomial.C ((24:E)^(5-i))*MvPolynomial.map (algebraMap (Polynomial k) E) (V ⟨i,hi⟩) else 0

theorem scalar_nonzero : (24:E) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)

variable {V : Fin 6 → Form k}
theorem Result.extra (h : Result ρ fam V) (d : Derivation ℤ E E) (hd : NaturalDeriv k d)
    (hl : ∃ i : Fin 6, 0 < i.val ∧ V i ≠ 0) : Pole.Extra d jets fam.labels (convertField E V) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨i,h₁,h₂⟩ := hl
    have hg : toE (V i) ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
      (IsFractionRing.injective (Polynomial k) E))).mpr h₂
    refine ⟨i,h₁,i.isLt,?_⟩
    rw [convertField,dif_pos i.isLt]
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ scalar_nonzero)) hg
  · intro i hi
    rw [convertField,dif_pos hi]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add,base_degree]
    exact (h.bounds ⟨i,hi⟩).1.trans (Nat.sub_le ..)
  · intro i hi
    rw [convertField,dif_pos hi]
    have hw := (h.bounds ⟨i,hi⟩).2
    rw [←base_index (E:=E)] at hw
    exact (WeightCap.const (w:=(Fin.val : Coord → ℕ)) ((24:E)^(5-i))).mul
      (show WeightCap Fin.val (61-3*i) (toE (V ⟨i,hi⟩)) from
         fun _ ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hw) |>.mono (by rw [zero_add])
  intro z hz
  let L := (fam.g z).map ρ
  have he := congrArg ν (h.hits z hz)
  rw [map_zero,evaluate,map_sum] at he
  rw [←he,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [convertField,dif_pos i.isLt,map_mul,eval_C]
  change (-d (ν (state L 3)))^i.val*((24:E)^(5-i.val)*eval (point E L) (toE (V i))) =
      ν ((-Fourth.last L)^i.val*24^(5-i.val)*eval (state L) (V i))
  rw [read_field,hd,map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,Fourth.last,mul_assoc]

theorem Result.small (h : Result ρ fam V)
    (hl : ¬∃ i : Fin 6, 0 < i.val ∧ V i ≠ 0) : Launch ρ fam (V 0) E := by
  push Not at hl
  have hn : V 0 ≠ 0 := by
    obtain ⟨i,h₀⟩ := h.live
    have hi : i=0 := by
      by_contra hb
      exact h₀ (hl i (by omega))
    exact hi ▸ h₀
  refine ⟨hn,(h.bounds 0).1.trans (by decide),(h.bounds 0).2.trans (by decide),
    (h.heights 0).trans (by decide),?_⟩
  intro z hz
  let L := (fam.g z).map ρ
  have he := h.hits z hz
  unfold evaluate at he
  rw [Fin.sum_univ_succ] at he
  have h₀ (i : Fin 5) : V i.succ = 0 := hl i.succ (by simp)
  have he' : (24:Polynomial k)^5 * eval (state L) (V 0) = 0 := by simpa [h₀] using he
  have ht := congrArg (algebraMap (Polynomial k) E) he'
  rw [map_mul,map_pow,map_ofNat,map_zero] at ht
  change eval (point E L) (toE (V 0)) = 0
  rw [read_field]
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ scalar_nonzero)

end JointSeed.Quintic

open JointSeed.Fourth

def MotionData (g : Concrete k fam jets) : Prop :=
  ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
    w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (jets z) X₀ = eval (jets z) Y₀ * g.d (jets z 3)

set_option maxHeartbeats 3200000 in
theorem fast_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102) (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧ ((F.totalDegree ≤ 222 ∧ Raw.index F ≤ 96) ∨ MotionData (ρ:=ρ) g) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    refine ⟨A,⟨hn,h.left.1.trans (by decide),h.left.2.trans (by decide),h.fh.trans (by decide),?_⟩,
      Or.inl h.left⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)
    exact (mul_eq_zero.mp hh).resolve_left h₂
  obtain ⟨F,hF⟩ := launch (E:=E) ρ fam fit
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨F,hF,Or.inr ⟨toE A,toE Q,165*178315-132102,h.bounds,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩


def MoreData (g : Concrete k fam jets) : Prop :=
  ∃ V, Pole.Extra g.d jets fam.labels V

theorem complete_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧
      ((F.totalDegree ≤ 137 ∧ Raw.index F ≤ 61) ∨ (MoreData (ρ:=ρ) g ∧
        ((F.totalDegree ≤ 222 ∧ Raw.index F ≤ 96) ∨ MotionData (ρ:=ρ) g))) := by
  obtain ⟨V,hV⟩ := JointSeed.Quintic.exists_equation ρ fam fit
  by_cases hl : ∃ i : Fin 6, 0 < i.val ∧ V i ≠ 0
  · obtain ⟨F,hF,hm⟩ := fast_launch ρ fam fit g
    exact ⟨F,hF,Or.inr ⟨⟨_,hV.extra g.d g.properties.deriv hl⟩,hm⟩⟩
  exact ⟨V 0,hV.small (E:=E) hl,Or.inl (hV.bounds 0)⟩
end Pine71.Contact
end
end UnitQuinticStarter

section UnitBasinSurface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}

structure WideBounds (F G : MvPolynomial Coord E) : Prop where
  first : WeightCap (fun _ => 1) 222 F
  next : WeightCap Fin.val 96 F
  lead : WeightCap (fun _ => 1) 222 G
  endCap : WeightCap Fin.val 96 G

theorem WideBounds.one (h : WideBounds F G) (d : Derivation ℤ E E) (hb : 444 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=222) (b:=222) h.lead (h.first.mono (by decide)) le_rfl hb (by omega) (after_one 3)

theorem WideBounds.idx (h : WideBounds F G) (d : Derivation ℤ E E) (hb : 193 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=96) (b:=97) h.endCap (h.next.mono (by decide)) (by decide) hb
    ((show (0:Coord).val ≤ 193 by decide).trans hb) (after_index 3)

theorem WideBounds.stream (h : WideBounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 444 ≤ s) (hv : 193 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem WideBounds.allowed (h : WideBounds F G) (hc : Speeds B l s v) (hs : 444 ≤ s)
    (hv : 193 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem WideBounds.curves [CharP E 2130706433] (h : WideBounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 444 ≤ s) (hv : 193 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 222 96 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 222 < 2130706433)
      hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
  rw [←load_incident,add_div]
  let S := incident P T j
  have hi : S ⊆ T := incident_sub
  have hz : ∀ z ∈ S, j z ∈ zeroLocus E P := fun _ h => (mem_incident.mp h).2
  apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
  let W := S.filter fun z => eval (j z) G ≠ 0
  have hw : W ⊆ S := filter_subset _ _
  have sub := hj.sub (hw.trans hi) (le_refl 3)
  have hc' := h.stream sub hc hs hv (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => he z (hi (hw hz)))
  refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz' => hz z (hw hz'))
  simpa only [Motion.flow,eval_X,engine] using sub.values


theorem WideBounds.data (h : WideBounds F G) (hs : 444 ≤ s) (hv : 193 ≤ v) :
    Pole.Data (driver F G) (s/2) ((v+1)/2) := by
  refine ⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d => ?_⟩
  change WeightCap _ _ (-(24*F)) ∧ WeightCap _ _ (-(24*F))
  rw [← neg_mul]
  have he : -(24:MvPolynomial Coord E) = C (-(24:E)) := by simp [map_ofNat]
  rw [he]
  exact ⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Pine71.Contact.JointSeed.Fourth

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

open Contact.JointSeed.Fourth

variable {X₀ Y₀ : MvPolynomial Coord E} {c : ℚ} {w₂ : ℕ}

theorem Heavy.pick_wider [CharP E 2130706433]
    (hh : Heavy B₀ G T j₀ s v₀ l c 22000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 275) (hw' : w₀ ≤ 120)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 444 ≤ s ∧ 193 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 275 ∧ a ≤ 120 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
  have small (R : MvPolynomial Coord E) (b₁ a : ℕ) (hf : Law R 3 b₁ a)
      (hb₁ : b₁ ≤ 275) (ha₁ : a ≤ 120) (hu₁ : 2*(b₁-1) ≤ s) (hv₁ : 2*(a-3)+1 ≤ v₀) (hmem : R ∈ G) (hunk : pderiv 3 R ∉ G)
      (hRk : ShortEq k R) :
      ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 275 ∧ a ≤ 120 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
    refine ⟨Pole.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
      Pole.from_law hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first,Pole.implicit_mover];exact hf.first he.ordinary (by omega)
    · rw [he.second,Pole.implicit_mover];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    rw [Pole.implicit_mover]
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
  · obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
      hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
    exact small R b₀ a hf hb' (by omega) hb (by omega) hmem hunk (hder.graph_short hd hU hu' (hu.ordinary.trans hb'))
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 222 96 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 222 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    exact small R 222 a hf (by decide) (by omega) (by omega) (by omega) hmem hunk
      (hder.graph_short hd hy' hy'' (hlaw.ordinary.trans (by decide)))
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨driver X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.graph_short hd hU hu' (hu.ordinary.trans hb'),hh₁.data hsf hvf,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first,driver_mover];exact hh₁.one d hsf
  · rw [he.second,driver_mover];exact hh₁.idx d hvf
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  rw [driver_mover]
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

theorem JetData.graph_wider [CharP E 2130706433]
    {δ₁ : ℕ} (hδ : 132 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 548)
    (hu : Law U 3 b₀ w₀) (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 444 ≤ s ∧ 193 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 275) (hw' : w₀ ≤ 120) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 348 ∧ WeightCap Fin.val 151 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117790 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.graph_costs (l:=l) hδ hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(22000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur : RateCap (B₀.chart E) P W₀ j₀ (fun _ => 1) 1 C₀ := by
    rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
    · exact ((hj.curve hu hi (by omega : b₀<2130706433) he (by omega) (by omega) hr
        (by omega) (by omega)).restrict hP)
    exact hh₁.curves (I₀:=P) hj he hsf hvf hy
      (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 ≤ (1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 22000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_wider he hj hs hv hd' hu hi hb' hw' hU hu' hbase
      (mode.imp_right (by
        rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
        exact ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,fun z hz => h₇ z (hW hz)⟩))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 22000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.graph_trim hδ (hbudget.sub (hS.trans hW)) (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    (Pole.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
    hdata h₁ h₂ (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
    hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk

end Pine71
end
end
end UnitBasinSurface

section UnitBasinMotion
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}



open JointSeed.Fourth

theorem basin_motion (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
      w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (fieldJet E ρ fam z) X₀ = eval (fieldJet E ρ fam z) Y₀ * g.d (fieldJet E ρ fam z 3) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  have hb := h.bounds (E:=E)
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    have hA' : toE A ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
      (IsFractionRing.injective (Polynomial k) E))).mpr hn
    refine ⟨toE A,toE A,165*178315,⟨hb.first,hb.next,hb.first,hb.next⟩,hA',
      polyBox_map (altitude_iff.mp h.fh.le),by decide,?_⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := JointSeed.Quintic.scalar_nonzero
    rw [(mul_eq_zero.mp hh).resolve_left h₂,mul_zero,zero_mul]
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨toE A,toE Q,165*178315-132102,
    ⟨hb.first,hb.next,hb.lead.mono (by decide),hb.endCap.mono (by decide)⟩,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩

theorem basin_extra (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ V, Pole.Extra g.d (fieldJet E ρ fam) fam.labels V 64 := by
  obtain ⟨V,hV⟩ := JointSeed.Quintic.exists_equation ρ fam fit
  by_cases hl : ∃ i : Fin 6, 0 < i.val ∧ V i ≠ 0
  · have h := hV.extra g.d g.properties.deriv hl
    exact ⟨_,h.live,h.ordinary,fun i hi => (h.index i hi).mono (by omega),h.value⟩
  have h := hV.small (E:=E) hl
  have hn : toE (V 0) ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr h.ne
  let L : ℕ → MvPolynomial Coord E := fun i => if i=1 then toE (V 0) else 0
  refine ⟨L,⟨1,by decide,by decide,by simpa [L] using hn⟩,?_,?_,?_⟩
  · intro i hi
    unfold L
    split
    · rw [base_degree]
      exact (hV.bounds 0).1.trans (by decide)
    simp
  · intro i hi
    unfold L
    split
    · subst i
      have hw : Raw.index (V 0) ≤ 61 := (hV.bounds 0).2.trans (by decide)
      rw [←base_index (E:=E)] at hw
      exact fun _ ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hw
    exact fun _ ha => False.elim (by simp at ha)
  intro z hz
  apply sum_eq_zero
  intro i hi
  unfold L
  split <;> simp [h.vanishes z hz]

end Pine71.Contact
end
end UnitBasinMotion

section UnitReserveTrial
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem reserve_mid (mini : Supply f.labels y 348 151 348 (compactRow k f.labels y 348) compactSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (hu : u ≤ 120)
    (hs₀ : (occupancy 348 151 b u 0 0 0 348:ℚ) < compactSum) (hwide : 188 ≤ MidsRate b u)
    (he : MidLicensed 144500 63000 b u r t z n (graphFee 270) longSum) :
    T.card < n := by
  have hx := mini.compactAux (Prior.none _ _ _ _ _) h.toTypeCap h.derivative
    (h.coprime (fun _ _ => by simp)) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine MidLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (MidsRate b u) (MidvRate u) := ht.speed
  have high : MidvRate u = 76 ∨ 95 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hu' : 2*(u-3)+1 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hb : 2*(b-1) ≤ MidsRate b u := by unfold MidsRate;omega
  have hb' : MidsRate b u ≤ 548 := by
    have := h.small
    unfold MidsRate MidvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117790 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (MidsRate b u) (MidvRate u) 270 g.d y S := Or.inl le_rfl
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced (by decide : 132 ≤ 270) budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hwide high hb'
      (h.toTypeCap.model ht.toRoom).law
      (Or.inl ⟨hb,hu'⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Pine71.Layers
end
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {b u v i s j m n l r t z a A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window}

def reserveGate (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Midmv b u s b u
  let c := Midmv b u s r t
  let y := Midmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*MidvRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*MidvRate u ∧
    117790*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    validI (occI 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (reserveGate b u r t z n m L₀ s f κ ε p q j) := by
  unfold reserveGate;dsimp only;infer_instance

theorem reserveGate.sound (hg : reserveGate b u r t z n m L₀ s f κ ε p q j) :
    MidGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Midhv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Midmv_eq hs]
    exact_mod_cast hk
  · rw [←Midmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Midhv_eq hs,←Midmv_eq hs,←Midmv_eq hs,←Midmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Midhv b u s) (Midmv b u s b u) (Midmv b u s r t)
      (↑(Midmv b u s 144503 63003+ε+z*Midmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def reserveWindow (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := MidvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 275 ∧ 0 < D.eps ∧
    reserveGate D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    reserveGate D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (reserveWindow D u r t z n f) := by
  unfold reserveWindow;dsimp only;infer_instance

theorem reserveWindow.sound (h : reserveWindow D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Midhv : b ≤ D.hi) :
    MidLicensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact MidLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Midhv



def extraWindow (W : Trial) (u : ℕ) (D : Window) :=
  if 500 ≤ D.first then
    u ≤ 120 ∧ compactI D.lo u ∧ 188 ≤ MidsRate D.lo u ∧
      reserveWindow { D with first := D.first-500 } u W.r W.t W.z (W.price u) (graphFee 270)
  else testI W false u D

instance : Decidable (extraWindow W u D) := by unfold extraWindow;infer_instance

theorem extraWindow.sound (h : extraWindow W u D) (hu : 3≤u) (hl : D.lo≤b) (hh : b≤D.hi) :
    Afford b u W.r W.t W.z (W.price u) := by
  unfold extraWindow at h
  split at h
  · obtain ⟨hb,hc,hs,he⟩ := h
    apply Or.inl
    intro E _ _ _ k₀ _ _ _ fam T y H D₀ m hf g hp hd ha hR hm h₀
    obtain ⟨hchar,ρ,fit,heq⟩ := g.fromFamily
    letI : CharP k₀ 2130706433 := hchar
    change y = fieldJet E ρ fam at heq
    subst y
    exact hf.reserve_mid (compact_supply ρ fam (fun {_} hz => fit _ hz))
      g hp hd ha hR hm h₀ hb (hc.sound hl) (by unfold MidsRate at hs ⊢;omega)
      (he.sound hu hl hh)
  exact testI.sound h hu hl hh

def extraCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ extraWindow W u D) && extraCover W u v (D.hi+1) L

theorem extraCover.sound {L : List Window} (hc : extraCover W u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    rw [extraCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [extraCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hn : b≤D.hi
    · exact hc.1.2.sound hu (hc.1.1.trans hl) hn
    exact ih hc.2 (by omega)

def extraScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => extraCover W i (limitA W a) (lowerI W false i) L &&
    extraScan W a v (i+1) M

theorem extraScan.sound {M : List (List Window)} (h : extraScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [extraScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [extraScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact extraCover.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def extraTrim (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && extraScan W a v 3 M && scanI W true 3 N

theorem extraTrim.sound {M N : List (List Window)} (h : extraTrim W a v M N = true) :
    Trimmed W a v := by
  simp only [extraTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤275 at hb
    change u+W.t≤120 at ht
    have hh : u-3 < 118 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤275 at hb;omega)
  exact fun _ _ hu => extraScan.sound hs hu hu

def extraTax (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && extraScan W a v 3 M && scanI W true 3 N

theorem extraTax.sound {M N : List (List Window)} (h : extraTax W a v M N = true) :
    Taxed W a v := by
  simp only [extraTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he hb ht _ _
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤275 at hb;omega)
  exact fun _ _ hu => extraScan.sound hs hu hu

end Pine71.Tests
end
end UnitReserveTrial

section UnitBasinTrial
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem reserve_high (mini : Supply f.labels y 348 151 348 (compactRow k f.labels y 348) compactSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (hu : u ≤ 120)
    (hs₀ : (occupancy 348 151 b u 0 0 0 348:ℚ) < compactSum) (hex : ∃ V, Pole.Extra g.d y f.labels V 64)
    (mode : ∃ F G q, WideBounds F G ∧ G ≠ 0 ∧ PolyBox k q G ∧
        q ≤ 1100000000 ∧ ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3))
    (he : DeepLicensed 144500 63000 b u r t z n (graphFee 166) longSum) :
    T.card < n := by
  have hx := mini.compactAux (Prior.none _ _ _ _ _) h.toTypeCap h.derivative
    (h.coprime (fun _ _ => by simp)) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine DeepLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  obtain ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩ := mode
  have he : Speeds B l (DeepsRate b u) (DeepvRate u) := ht.speed
  have high : 193 ≤ DeepvRate u := by unfold DeepvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117790 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (DeepsRate b u) (DeepvRate u) 166 g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    refine Or.inr ⟨by unfold DeepsRate;decide,64,by decide,?_,hex⟩
    unfold DeepvRate
    split <;> decide
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_wider (by decide : 132 ≤ 166) budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) (by unfold DeepsRate;decide) (Or.inr (by omega)) (by unfold DeepsRate;decide)
      (h.toTypeCap.model ht.toRoom).law
      (Or.inr ⟨X₀,Y₀,q,hb,hg,hG,hq,by unfold DeepsRate;decide,high,fun z hz => hlaw z (h.inside (hS hz))⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hb.curves hj he (by unfold DeepsRate;decide) high hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))


end Full
end Pine71.Layers
end
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {b u v i s j m n l r t z a A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window}

def Deephv (b u s : ℕ) :=
  let v := DeepvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Deepmv (b u s a w : ℕ) :=
  let v := DeepvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Deephv_eq (hs : 33*DeepvRate u ≤ s) (b : ℕ) : (Deephv b u s:ℚ) = DeepcostH b u s := by
  have he : 220*u*DeepvRate u ≤ 120*b*DeepvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*DeepvRate u),Nat.zero_le (b*DeepvRate u)]
  unfold Deephv DeepcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Deepmv_eq (hs : 33*DeepvRate u ≤ s) (b a w : ℕ) :
    (Deepmv b u s a w:ℚ) = DeepcostM b u s a w := by
  have he : 220*u*w*DeepvRate u ≤ 20*DeepvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*DeepvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*DeepvRate u)]
  unfold Deepmv DeepcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def deepGate (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Deepmv b u s b u
  let c := Deepmv b u s r t
  let y := Deepmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*DeepvRate u ≤ s ∧ 8880 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*DeepvRate u ∧
    117790*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    validI (occI 144500 63000 b u r t z) (Deephv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (deepGate b u r t z n m L₀ s f κ ε p q j) := by
  unfold deepGate;dsimp only;infer_instance

theorem deepGate.sound (hg : deepGate b u r t z n m L₀ s f κ ε p q j) :
    DeepGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Deephv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Deepmv_eq hs]
    exact_mod_cast hk
  · rw [←Deepmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Deephv_eq hs,←Deepmv_eq hs,←Deepmv_eq hs,←Deepmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Deephv b u s) (Deepmv b u s b u) (Deepmv b u s r t)
      (↑(Deepmv b u s 144503 63003+ε+z*Deepmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def deepWindow (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := DeepvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 275 ∧ 0 < D.eps ∧
    deepGate D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    deepGate D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (deepWindow D u r t z n f) := by
  unfold deepWindow;dsimp only;infer_instance

theorem deepWindow.sound (h : deepWindow D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Deephv : b ≤ D.hi) :
    DeepLicensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact DeepLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Deephv



def highWindow (W : Trial) (u : ℕ) (D : Window) :=
  if 1000 ≤ D.first then
    u ≤ 120 ∧ compactI D.lo u ∧
      deepWindow { D with first := D.first-1000 } u W.r W.t W.z (W.price u) (graphFee 166)
  else extraWindow W u D

instance : Decidable (highWindow W u D) := by unfold highWindow;infer_instance

theorem highWindow.sound (h : highWindow W u D) (hu : 3≤u) (hl : D.lo≤b) (hh : b≤D.hi) :
    Afford b u W.r W.t W.z (W.price u) := by
  unfold highWindow at h
  split at h
  · obtain ⟨hb,hc,he⟩ := h
    apply Or.inl
    intro E _ _ _ k₀ _ _ _ fam T y H D₀ m hf g hp hd ha hR hm h₀
    obtain ⟨hchar,ρ,fit,heq⟩ := g.fromFamily
    letI : CharP k₀ 2130706433 := hchar
    change y = fieldJet E ρ fam at heq
    subst y
    exact hf.reserve_high (compact_supply ρ fam (fun {_} hz => fit _ hz))
      g hp hd ha hR hm h₀ hb (hc.sound hl) (basin_extra ρ fam fit g) (basin_motion ρ fam fit g)
      (he.sound hu hl hh)
  exact extraWindow.sound h hu hl hh

def highCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ highWindow W u D) && highCover W u v (D.hi+1) L

theorem highCover.sound {L : List Window} (hc : highCover W u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    rw [highCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [highCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hn : b≤D.hi
    · exact hc.1.2.sound hu (hc.1.1.trans hl) hn
    exact ih hc.2 (by omega)

def highScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => highCover W i (limitA W a) (lowerI W false i) L &&
    highScan W a v (i+1) M

theorem highScan.sound {M : List (List Window)} (h : highScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [highScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [highScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact highCover.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def highTrim (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && highScan W a v 3 M && scanI W true 3 N

theorem highTrim.sound {M N : List (List Window)} (h : highTrim W a v M N = true) :
    Trimmed W a v := by
  simp only [highTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤275 at hb
    change u+W.t≤120 at ht
    have hh : u-3 < 118 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤275 at hb;omega)
  exact fun _ _ hu => highScan.sound hs hu hu

def smallScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (v < 2*i)
  | i,L::M => coverI W true i (a/2) ((i+2)/3) L && smallScan W a v (i+1) M

theorem smallScan.sound {M : List (List Window)} (h : smallScan W a v i M = true)
    (hi : i ≤ u) (hu : 3≤u) (he : u≤3*b) (ha : 2*b≤a) (hv : 2*u≤v) :
    allowed W true u b := by
  induction M generalizing i with
  | nil =>
    rw [smallScan,decide_eq_true_eq] at h
    omega
  | cons L M ih =>
    rw [smallScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact covered h.1 hu (by omega) (by omega)
    exact ih h.2 hi'

def highTax (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && highScan W a v 3 M && smallScan W a v 3 N

theorem highTax.sound {M N : List (List Window)} (h : highTax W a v M N = true) :
    Taxed W a v := by
  simp only [highTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he _ _ hb ht
    exact smallScan.sound hf hu hu he hb ht
  exact fun _ _ hu => highScan.sound hs hu hu

end Pine71.Tests
end
end UnitBasinTrial

section UnitEarlyStep2
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def late6 : Trial := ⟨2179,19,6,3,[24, 21, 18, 14, 10, 4]⟩
namespace Passlate6
def home : List (List Window) := [
  [⟨25,46,960,1800,897794098,4,1⟩,⟨47,256,1840,10200,3836921500,1,1⟩],
  [⟨22,63,840,2480,1474747363,4,1⟩,⟨64,256,2520,10200,5369423704,1,1⟩],
  [⟨19,72,720,2840,2029464182,4,1⟩,⟨73,256,2880,10200,6910497126,1,1⟩],
  [⟨15,32,560,1240,1649257563,5,1⟩,⟨33,256,1280,10200,8468796073,1,1⟩],
  [⟨11,69,400,2720,2925683708,4,1⟩,⟨70,256,2760,10200,10050726907,1,1⟩],
  [⟨5,27,363,1040,2447611565,4,1⟩,⟨28,256,1080,10200,11661826823,1,4⟩],
  [⟨3,123,429,4880,6028228241,4,1⟩,⟨124,256,4920,10200,13307157319,1,1⟩],
  [⟨4,247,495,9840,17339690961,5,4⟩,⟨248,256,9880,10200,14991440100,1,1⟩],
  [⟨4,256,561,10200,19711922395,4,5⟩],
  [⟨4,255,627,10160,21757749935,4,5⟩,⟨256,256,10200,10200,18494332834,1,1⟩],
  [⟨5,250,693,9960,23641133746,4,5⟩,⟨251,256,10000,10200,20321022815,1,1⟩],
  [⟨5,247,759,9840,25646724344,4,5⟩,⟨248,256,9880,10200,22202841195,1,1⟩],
  [⟨5,248,825,9880,30175368448,4,5⟩,⟨249,256,9920,10200,24143205304,1,1⟩],
  [⟨6,248,891,9880,32638894800,4,5⟩,⟨249,256,9920,10200,26145293754,1,1⟩],
  [⟨6,248,957,9880,35176388208,4,5⟩,⟨249,256,9920,10200,28212053480,1,1⟩],
  [⟨6,248,1023,9880,37791088589,4,5⟩,⟨249,256,9920,10200,30346207969,1,1⟩],
  [⟨7,248,1089,9880,40486000146,4,5⟩,⟨249,256,9920,10200,32550266534,1,1⟩],
  [⟨7,247,1155,9840,43154359807,4,5⟩,⟨248,256,9880,10200,34826534445,1,1⟩],
  [⟨7,246,1221,9800,45889731527,4,5⟩,⟨247,256,9840,10200,37177123659,1,1⟩],
  [⟨8,246,1287,9800,48821708641,4,6⟩,⟨247,256,9840,10200,39603963936,1,1⟩],
  [⟨8,246,1353,9800,51842803347,4,6⟩,⟨247,256,9840,10200,42108814099,1,1⟩],
  [⟨8,247,1419,9840,55104346985,4,6⟩,⟨248,256,9880,10200,44693273269,1,1⟩],
  [⟨9,248,1485,9880,58480956268,4,6⟩,⟨249,256,9920,10200,47358791912,1,1⟩],
  [⟨9,248,1551,9880,61803798166,4,7⟩,⟨249,256,9920,10200,50106682569,1,1⟩],
  [⟨9,248,1617,9880,65223643383,4,7⟩,⟨249,256,9920,10200,52938130177,1,1⟩],
  [⟨10,248,1683,9880,68741850782,4,7⟩,⟨249,256,9920,10200,55854201912,1,1⟩],
  [⟨10,248,1749,9880,72359650121,4,7⟩,⟨249,256,9920,10200,58855856498,1,1⟩],
  [⟨10,248,1815,9880,81581338186,4,6⟩,⟨249,256,9920,10200,61943952968,1,1⟩],
  [⟨11,248,1881,9880,85613804062,4,6⟩,⟨249,256,9920,10200,65119258853,1,7⟩],
  [⟨11,248,1947,9880,89751967142,4,6⟩,⟨249,256,9920,10200,68382457806,1,8⟩],
  [⟨11,248,2013,9880,93996740662,4,6⟩,⟨249,256,9920,10200,71734156666,1,9⟩],
  [⟨12,248,2079,9880,98348945512,4,6⟩,⟨249,256,9920,10200,75174891990,7,9⟩],
  [⟨12,248,2145,9880,102809317179,4,6⟩,⟨249,256,9920,10200,78705136058,8,10⟩],
  [⟨12,248,2211,9880,107378512234,4,7⟩,⟨249,256,9920,10200,82325302400,8,12⟩],
  [⟨13,248,2277,9880,112057114375,4,7⟩,⟨249,256,9920,10200,86035750854,9,13⟩],
  [⟨13,248,2343,9880,116845640029,5,7⟩,⟨249,256,9920,10200,156573179434,501,1⟩],
  [⟨13,248,2409,9880,121744543556,5,7⟩,⟨249,256,9920,10200,160452781417,501,1⟩],
  [⟨14,248,2475,9880,126754222051,5,7⟩,⟨249,256,9920,10200,164347144773,501,1⟩],
  [⟨14,248,2541,9880,131875019790,5,7⟩,⟨249,256,9920,10200,189966363045,501,1⟩],
  [⟨14,248,2607,9880,137107232317,5,7⟩,⟨249,256,9920,10200,194295914621,501,1⟩],
  [⟨15,248,2673,9880,142451110221,5,7⟩,⟨249,256,9920,10200,198641275216,501,1⟩],
  [⟨15,245,2739,9760,146432474115,5,7⟩,⟨246,256,9800,10200,203002539810,501,1⟩],
  [⟨15,239,2805,9520,148849357686,5,1⟩,⟨240,256,9560,10200,207379791746,501,1⟩],
  [⟨16,239,2871,9520,154323912730,5,1⟩,⟨240,256,9560,10200,211773103869,501,1⟩],
  [⟨16,233,2937,9280,156542857014,5,1⟩,⟨234,256,9320,10200,216182539532,501,1⟩],
  [⟨16,228,3003,9080,159165603187,5,1⟩,⟨229,256,9120,10200,220608153501,501,1⟩],
  [⟨17,229,3069,9120,165303154026,5,1⟩,⟨230,256,9160,10200,225049992749,501,1⟩],
  [⟨17,224,3135,8920,167786865772,5,1⟩,⟨225,256,8960,10200,229508097181,501,1⟩],
  [⟨17,228,3201,9080,181606547514,5,1⟩,⟨229,256,9120,10200,236804320555,501,1⟩],
  [⟨18,229,3267,9120,188288972449,5,1⟩,⟨230,256,9160,10200,244224127778,501,1⟩],
  [⟨18,225,3333,8960,191481154695,5,1⟩,⟨226,256,9000,10200,251767703580,501,1⟩],
  [⟨18,222,3399,8840,195312582609,5,1⟩,⟨223,256,8880,10200,259435200978,501,1⟩],
  [⟨19,224,3465,8920,203005092435,5,1⟩,⟨225,256,8960,10200,266277021791,501,1⟩],
  [⟨19,221,3531,8800,206839806949,5,1⟩,⟨222,256,8840,10200,272221832010,501,1⟩],
  [⟨19,218,3597,8680,210598998978,5,1⟩,⟨219,256,8720,10200,278217363973,501,1⟩],
  [⟨20,256,8880,8880,430773925145,1005,1⟩],
  [⟨20,256,8880,8880,436753651356,1005,1⟩],
  [⟨20,256,3795,10200,349589731172,505,1⟩],
  [⟨21,256,3861,10200,356902430522,505,1⟩],
  [⟨21,256,3927,10200,364277210694,505,1⟩],
  [⟨21,256,3993,10200,371714477610,505,1⟩],
  [⟨22,256,4059,10200,379214621179,505,1⟩],
  [⟨22,256,4125,10200,386778015572,505,1⟩],
  [⟨22,256,4191,10200,394405019503,505,1⟩],
  [⟨23,256,4257,10200,402095976507,505,1⟩],
  [⟨23,256,4323,10200,409851215215,505,1⟩],
  [⟨23,256,4389,10200,417671049634,505,1⟩],
  [⟨24,256,4455,10200,425555779418,505,1⟩],
  [⟨24,256,4521,10200,433505690142,505,1⟩],
  [⟨24,256,4587,10200,441521053571,505,1⟩],
  [⟨25,256,4653,10200,449602127927,505,1⟩],
  [⟨25,256,4719,10200,457749158157,505,1⟩],
  [⟨25,256,4785,10200,465962376193,506,1⟩],
  [⟨26,256,4851,10200,474242001209,506,1⟩],
  [⟨26,256,4917,10200,482588239883,506,1⟩],
  [⟨26,256,4983,10200,491001286642,506,1⟩],
  [⟨27,256,5049,10200,499481323917,506,1⟩],
  [⟨27,256,5115,10200,508028522385,506,1⟩],
  [⟨27,256,5181,10200,516643041213,506,1⟩],
  [⟨28,256,5247,10200,525325028293,506,1⟩],
  [⟨28,256,5313,10200,534074620477,506,1⟩],
  [⟨28,256,5379,10200,542891943809,506,1⟩],
  [⟨29,256,5445,10200,551777113750,506,1⟩],
  [⟨29,256,5511,10200,560730235395,506,1⟩],
  [⟨29,256,5577,10200,569751403699,506,1⟩],
  [⟨30,256,5643,10200,578840703685,506,1⟩],
  [⟨30,256,5709,10200,587998210653,507,1⟩],
  [⟨30,256,5775,10200,597223990389,507,1⟩],
  [⟨31,256,5841,10200,606518099364,507,1⟩],
  [⟨31,256,5907,10200,615880584929,507,1⟩],
  [⟨31,256,5973,10200,625311485511,507,1⟩],
  [⟨32,256,6039,10200,634810830798,507,1⟩],
  [⟨32,256,6105,10200,644378641928,507,1⟩],
  [⟨32,256,6171,10200,654014931665,507,1⟩],
  [⟨33,256,6237,10200,663719704577,507,1⟩],
  [⟨33,256,6303,10200,673492957207,508,1⟩],
  [⟨33,256,6369,10200,683334678244,508,1⟩],
  [⟨34,256,6435,10200,693244848684,508,1⟩],
  [⟨34,256,6501,10200,703223441992,508,1⟩],
  [⟨34,256,6567,10200,713270424257,508,1⟩],
  [⟨35,256,6633,10200,723385754347,508,1⟩],
  [⟨35,256,6699,10200,733569384056,509,1⟩],
  [⟨35,256,6765,10200,743821258247,509,1⟩],
  [⟨36,256,6831,10200,754141315000,509,1⟩],
  [⟨36,256,6897,10200,764529485742,509,1⟩],
  [⟨36,256,6963,10200,774985695388,510,1⟩],
  [⟨37,256,7029,10200,785509862467,510,1⟩],
  [⟨37,256,7095,10200,796101899252,510,1⟩],
  [⟨37,256,7161,10200,806761711883,510,1⟩],
  [⟨38,256,7227,10200,817489200490,511,1⟩],
  [⟨38,256,7293,10200,828284259306,511,1⟩],
  [⟨38,256,7359,10200,839146776786,512,1⟩]]
def far : List (List Window) := [
  [⟨1,128,0,0,1,0,0⟩],
  [⟨2,128,0,0,1,0,0⟩],
  [⟨2,128,0,0,1,0,0⟩],
  [⟨2,128,0,0,1,0,0⟩],
  [⟨3,128,0,0,1,0,0⟩],
  [⟨3,128,0,0,1,0,0⟩],
  [⟨3,128,0,0,1,0,0⟩],
  [⟨4,128,0,0,1,0,0⟩],
  [⟨4,128,0,0,1,0,0⟩],
  [⟨4,128,0,0,1,0,0⟩],
  [⟨5,128,0,0,1,0,0⟩],
  [⟨5,128,0,0,1,0,0⟩],
  [⟨5,128,0,0,1,0,0⟩],
  [⟨6,128,0,0,1,0,0⟩],
  [⟨6,128,0,0,1,0,0⟩],
  [⟨6,128,0,0,1,0,0⟩],
  [⟨7,128,0,0,1,0,0⟩],
  [⟨7,128,0,0,1,0,0⟩],
  [⟨7,128,0,0,1,0,0⟩],
  [⟨8,128,0,0,1,0,0⟩],
  [⟨8,128,0,0,1,0,0⟩],
  [⟨8,128,0,0,1,0,0⟩],
  [⟨9,128,0,0,1,0,0⟩],
  [⟨9,128,0,0,1,0,0⟩],
  [⟨9,128,0,0,1,0,0⟩],
  [⟨10,128,0,0,1,0,0⟩],
  [⟨10,128,0,0,1,0,0⟩],
  [⟨10,128,0,0,1,0,0⟩],
  [⟨11,128,0,0,1,0,0⟩],
  [⟨11,128,0,0,1,0,0⟩],
  [⟨11,128,0,0,1,0,0⟩],
  [⟨12,128,0,0,1,0,0⟩],
  [⟨12,128,2145,5080,42871355381,4,1⟩],
  [⟨12,128,2211,5080,44565740263,4,1⟩],
  [⟨13,128,2277,5080,46291933154,4,1⟩],
  [⟨13,128,2343,5080,48050113962,4,1⟩],
  [⟨13,128,2409,5080,49840437645,4,1⟩],
  [⟨14,128,2475,5080,51663035463,4,1⟩],
  [⟨14,128,2541,5080,53518016176,4,1⟩],
  [⟨14,128,2607,5080,55405467176,4,1⟩],
  [⟨15,128,2673,5080,57325455582,4,1⟩],
  [⟨15,128,2739,5080,59278029269,4,1⟩],
  [⟨15,128,2805,5080,61263217844,4,1⟩],
  [⟨16,128,2871,5080,63281033579,4,1⟩],
  [⟨16,128,2937,5080,65331472280,4,1⟩],
  [⟨16,128,3003,5080,67414514124,4,1⟩],
  [⟨17,128,3069,5080,69530124430,4,1⟩],
  [⟨17,128,3135,5080,71678254404,4,1⟩],
  [⟨17,128,3201,5080,73858841822,4,1⟩],
  [⟨18,128,3267,5080,76071811688,4,1⟩],
  [⟨18,128,3333,5080,78317076840,4,1⟩],
  [⟨18,128,3399,5080,80594538525,4,1⟩],
  [⟨19,128,3465,5080,82904086939,4,1⟩],
  [⟨19,128,3531,5080,85245601727,4,1⟩],
  [⟨19,128,3597,5080,87618952457,4,1⟩]]
theorem valid : Trimmed late6 0 0 :=
  highTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate6
def late7 : Trial := ⟨1793,14,7,16,[27, 24, 20, 16, 10, 3]⟩
namespace Passlate7
def home : List (List Window) := [
  [⟨28,48,1080,1880,832267519,4,1⟩,⟨49,261,1920,10400,3514897223,1,1⟩],
  [⟨25,103,960,4080,1715296933,4,1⟩,⟨104,261,4120,10400,4921010660,1,1⟩],
  [⟨21,57,800,2240,1636771211,4,1⟩,⟨58,261,2280,10400,6338012651,1,1⟩],
  [⟨17,89,640,3520,2512011859,5,1⟩,⟨90,261,3560,10400,7774936809,1,1⟩],
  [⟨11,46,400,1800,2163900226,4,1⟩,⟨47,261,1840,10400,9238702107,1,4⟩],
  [⟨4,14,363,520,1601456420,4,1⟩,⟨15,197,560,7840,5235950630,4,5⟩,⟨198,261,7880,10400,10735365292,1,1⟩],
  [⟨3,111,429,4400,5207169491,4,1⟩,⟨112,261,4440,10400,12270473166,1,1⟩],
  [⟨4,181,495,7200,7645885156,4,5⟩,⟨182,261,7240,10400,13849181409,1,1⟩],
  [⟨4,176,561,7000,8430786072,4,5⟩,⟨177,261,7040,10400,15476299169,1,1⟩],
  [⟨4,238,627,9480,19205029664,4,5⟩,⟨239,261,9520,10400,17156307902,1,1⟩],
  [⟨5,233,693,9280,20874013947,4,5⟩,⟨234,261,9320,10400,18893371650,1,1⟩],
  [⟨5,230,759,9160,22660139610,4,5⟩,⟨231,261,9200,10400,20691345430,1,1⟩],
  [⟨5,237,825,9440,27086344138,4,5⟩,⟨238,261,9480,10400,22553784322,1,1⟩],
  [⟨6,235,891,9360,29194903637,4,5⟩,⟨236,261,9400,10400,24483954113,1,1⟩],
  [⟨6,233,957,9280,31347861575,4,5⟩,⟨234,261,9320,10400,26484843636,1,1⟩],
  [⟨6,231,1023,9200,33545622415,4,5⟩,⟨232,261,9240,10400,28559178544,1,1⟩],
  [⟨7,230,1089,9160,35886328520,4,5⟩,⟨231,261,9200,10400,30709436173,1,1⟩],
  [⟨7,230,1155,9160,38396228139,4,6⟩,⟨231,261,9200,10400,32937861075,1,1⟩],
  [⟨7,229,1221,9120,40871887878,4,6⟩,⟨230,261,9160,10400,35246480864,1,7⟩],
  [⟨8,229,1287,9120,43537753134,4,6⟩,⟨230,261,9160,10400,37637122025,1,8⟩],
  [⟨8,230,1353,9160,46424786128,4,6⟩,⟨231,261,9200,10400,95885083690,501,1⟩],
  [⟨8,231,1419,9200,49420067149,4,6⟩,⟨232,261,9240,10400,99453584987,501,1⟩],
  [⟨9,232,1485,9240,52526645803,4,7⟩,⟨233,261,9280,10400,103034425682,501,1⟩],
  [⟨9,233,1551,9280,55747438345,4,7⟩,⟨234,261,9320,10400,106628182155,501,1⟩],
  [⟨9,232,1617,9240,58722765735,4,7⟩,⟨233,261,9280,10400,110235351212,501,1⟩],
  [⟨10,232,1683,9240,61961096761,4,8⟩,⟨233,261,9280,10400,113856362078,501,1⟩],
  [⟨10,233,1749,9280,65501478241,4,8⟩,⟨234,261,9320,10400,117491586270,501,1⟩],
  [⟨10,244,1815,9720,76380844312,5,8⟩,⟨245,261,9760,10400,121141345795,501,1⟩],
  [⟨11,244,1881,9720,80276004542,5,9⟩,⟨245,261,9760,10400,124805919990,501,1⟩],
  [⟨11,244,1947,9720,84278055895,5,9⟩,⟨245,261,9760,10400,128485551260,501,1⟩],
  [⟨11,239,2013,9520,86997243761,5,8⟩,⟨240,261,9560,10400,132180449931,501,1⟩],
  [⟨12,237,2079,9440,90543423794,5,8⟩,⟨238,261,9480,10400,135890798352,501,1⟩],
  [⟨12,229,2145,9120,92254492741,5,7⟩,⟨230,261,9160,10400,139616754401,501,1⟩],
  [⟨12,221,2211,8800,93786587569,5,6⟩,⟨222,261,8840,10400,143358454477,501,1⟩],
  [⟨13,219,2277,8720,97220644714,5,1⟩,⟨220,261,8760,10400,147116016080,501,1⟩],
  [⟨13,212,2343,8440,98840446749,5,1⟩,⟨213,261,8480,10400,150889540026,501,1⟩],
  [⟨13,206,2409,8200,100673938389,5,1⟩,⟨207,261,8240,10400,154679112372,501,1⟩],
  [⟨14,205,2475,8160,104398544079,5,1⟩,⟨206,261,8200,10400,158484806087,501,1⟩],
  [⟨14,199,2541,7920,106037061532,5,1⟩,⟨200,261,7960,10400,184872592959,501,1⟩],
  [⟨14,193,2607,7680,107515298811,5,1⟩,⟨194,261,7720,10400,189137659600,501,1⟩],
  [⟨15,193,2673,7680,111643407744,5,1⟩,⟨194,261,7720,10400,193419843674,501,1⟩],
  [⟨15,188,2739,7480,113397555067,5,1⟩,⟨189,261,7520,10400,197719221728,501,1⟩],
  [⟨15,183,2805,7280,115011588756,5,1⟩,⟨184,261,7320,10400,202035859417,501,1⟩],
  [⟨16,183,2871,7280,119163866763,5,1⟩,⟨184,261,7320,10400,206034673522,501,1⟩],
  [⟨16,179,2937,7120,121152753578,5,1⟩,⟨180,261,7160,10400,209972820958,501,1⟩],
  [⟨16,175,3003,6960,123028590669,5,1⟩,⟨176,261,7000,10400,213915489881,501,1⟩],
  [⟨17,175,3069,6960,127221610761,5,1⟩,⟨176,261,7000,10400,217862794424,501,1⟩],
  [⟨17,172,3135,6840,129586702405,5,1⟩,⟨173,261,6880,10400,221814840306,501,1⟩],
  [⟨17,175,3201,6960,140190111439,5,1⟩,⟨176,261,7000,10400,227290838869,501,1⟩],
  [⟨18,177,3267,7040,146121931798,5,1⟩,⟨178,261,7080,10400,232819653703,501,1⟩],
  [⟨18,174,3333,6920,148591780138,5,1⟩,⟨175,261,6960,10400,238401782909,501,1⟩],
  [⟨18,171,3399,6800,150971433000,5,1⟩,⟨172,261,6840,10400,244037706404,501,1⟩],
  [⟨19,173,3465,6880,157182045291,6,1⟩,⟨174,261,6920,10400,249727886239,501,1⟩],
  [⟨19,171,3531,6800,160324512999,6,1⟩,⟨172,261,6840,10400,255472766927,501,1⟩],
  [⟨19,169,3597,6720,163423015273,6,1⟩,⟨170,261,6760,10400,261272775764,501,1⟩],
  [⟨20,261,8880,8880,406858001223,1007,1⟩],
  [⟨20,261,8880,8880,412524191012,1007,1⟩],
  [⟨20,261,8880,8880,418191646039,1007,1⟩],
  [⟨21,261,8880,8880,423860588874,1007,1⟩],
  [⟨21,261,8880,8880,429531230322,1007,1⟩],
  [⟨21,261,8880,8880,435203770186,1007,1⟩],
  [⟨22,261,8880,8880,440878397960,1007,1⟩],
  [⟨22,261,8880,8880,446555293480,1007,1⟩],
  [⟨22,261,8880,8880,452234627519,1007,1⟩],
  [⟨23,261,8880,8880,457916562341,1006,1⟩],
  [⟨23,261,8880,8880,463601252212,1006,1⟩],
  [⟨23,261,8880,8880,469288843879,1006,1⟩],
  [⟨24,261,8880,8880,474979477006,1006,1⟩],
  [⟨24,261,8880,8880,480673284589,1006,1⟩],
  [⟨24,261,8880,8880,486370393334,1006,1⟩],
  [⟨25,261,8880,8880,492070924017,1006,1⟩],
  [⟨25,261,8880,8880,497774991811,1006,1⟩],
  [⟨25,261,4785,10400,442707742343,507,1⟩],
  [⟨26,261,4851,10400,450852436028,507,1⟩],
  [⟨26,261,4917,10400,459068523366,507,1⟩],
  [⟨26,261,4983,10400,467356168072,507,1⟩],
  [⟨27,261,5049,10400,475715521433,507,1⟩],
  [⟨27,261,5115,10400,484146722604,507,1⟩],
  [⟨27,261,5181,10400,492649898908,508,1⟩],
  [⟨28,261,5247,10400,501225166116,508,1⟩],
  [⟨28,261,5313,10400,509872628732,508,1⟩],
  [⟨28,261,5379,10400,518592380266,508,1⟩],
  [⟨29,261,5445,10400,527384503502,508,1⟩],
  [⟨29,261,5511,10400,536249070758,508,1⟩],
  [⟨29,261,5577,10400,545186144145,509,1⟩],
  [⟨30,261,5643,10400,554195775810,509,1⟩],
  [⟨30,261,5709,10400,563278008185,509,1⟩],
  [⟨30,261,5775,10400,572432874220,509,1⟩],
  [⟨31,261,5841,10400,581660397615,509,1⟩],
  [⟨31,261,5907,10400,590960593044,510,1⟩],
  [⟨31,261,5973,10400,600333466374,510,1⟩],
  [⟨32,261,6039,10400,609779014877,510,1⟩],
  [⟨32,261,6105,10400,619297227439,511,1⟩],
  [⟨32,261,8880,8880,624338107029,1001,1⟩],
  [⟨33,261,8880,8880,630145998372,1001,1⟩],
  [⟨33,261,8880,8880,635959087471,1001,1⟩],
  [⟨33,261,8880,8880,641777413599,1001,1⟩],
  [⟨34,261,8880,8880,647601014495,1001,1⟩],
  [⟨34,261,8880,8880,653429926422,1001,1⟩],
  [⟨34,261,8880,8880,659264184235,1001,1⟩],
  [⟨35,261,8880,8880,665103821438,1001,1⟩],
  [⟨35,261,8880,8880,670948870237,1001,1⟩],
  [⟨35,261,8880,8880,676799361599,1001,1⟩],
  [⟨36,261,8880,8880,682655325298,1001,1⟩],
  [⟨36,261,8880,8880,688516789966,1001,1⟩],
  [⟨36,261,8880,8880,694383783137,1001,1⟩],
  [⟨37,261,8880,8880,700256331294,1001,1⟩],
  [⟨37,261,8880,8880,706134459905,1001,1⟩],
  [⟨37,261,8880,8880,712018193468,1001,1⟩],
  [⟨38,261,8880,8880,717907555548,1001,1⟩],
  [⟨38,261,8880,8880,723802568809,1001,1⟩]]
def far : List (List Window) := [
  [⟨1,130,0,0,1,0,0⟩],
  [⟨2,130,0,0,1,0,0⟩],
  [⟨2,130,0,0,1,0,0⟩],
  [⟨2,130,0,0,1,0,0⟩],
  [⟨3,130,0,0,1,0,0⟩],
  [⟨3,130,0,0,1,0,0⟩],
  [⟨3,130,0,0,1,0,0⟩],
  [⟨4,130,0,0,1,0,0⟩],
  [⟨4,130,0,0,1,0,0⟩],
  [⟨4,130,0,0,1,0,0⟩],
  [⟨5,130,0,0,1,0,0⟩],
  [⟨5,130,0,0,1,0,0⟩],
  [⟨5,130,0,0,1,0,0⟩],
  [⟨6,130,0,0,1,0,0⟩],
  [⟨6,130,0,0,1,0,0⟩],
  [⟨6,130,0,0,1,0,0⟩],
  [⟨7,130,0,0,1,0,0⟩],
  [⟨7,130,0,0,1,0,0⟩],
  [⟨7,130,0,0,1,0,0⟩],
  [⟨8,130,0,0,1,0,0⟩],
  [⟨8,130,0,0,1,0,0⟩],
  [⟨8,130,0,0,1,0,0⟩],
  [⟨9,130,0,0,1,0,0⟩],
  [⟨9,130,0,0,1,0,0⟩],
  [⟨9,130,0,0,1,0,0⟩],
  [⟨10,130,0,0,1,0,0⟩],
  [⟨10,130,0,0,1,0,0⟩],
  [⟨10,130,0,0,1,0,0⟩],
  [⟨11,130,1881,5160,34400607080,4,1⟩],
  [⟨11,130,1947,5160,35936385243,4,1⟩],
  [⟨11,130,2013,5160,37505079522,4,1⟩],
  [⟨12,130,2079,5160,39106949634,4,1⟩],
  [⟨12,130,2145,5160,40742223513,4,1⟩],
  [⟨12,130,2211,5160,42411099098,4,1⟩],
  [⟨13,130,2277,5160,44113746034,4,1⟩],
  [⟨13,130,2343,5160,45850307293,4,1⟩],
  [⟨13,130,2409,5160,47620900714,4,1⟩],
  [⟨14,130,2475,5160,49425620456,4,1⟩],
  [⟨14,130,2541,5160,51264538377,4,1⟩],
  [⟨14,130,2607,5160,53137705324,4,1⟩],
  [⟨15,130,2673,5160,55045152352,4,1⟩],
  [⟨15,130,2739,5160,56986891871,4,1⟩],
  [⟨15,130,2805,5160,58962918713,4,1⟩],
  [⟨16,130,2871,5160,60973211141,4,1⟩],
  [⟨16,130,2937,5160,63017731784,5,1⟩],
  [⟨16,130,3003,5160,65096428516,5,1⟩],
  [⟨17,130,3069,5160,67209235276,5,1⟩],
  [⟨17,130,3135,5160,69356072826,5,1⟩],
  [⟨17,130,3201,5160,71536849468,5,1⟩],
  [⟨18,130,3267,5160,73751461703,5,1⟩],
  [⟨18,130,3333,5160,75999794848,5,1⟩],
  [⟨18,130,3399,5160,78281723607,5,1⟩],
  [⟨19,130,3465,5160,80597112604,5,1⟩],
  [⟨19,130,3531,5160,82945816881,5,1⟩]]
theorem valid : Trimmed late7 0 0 :=
  highTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate7
end Pine71.Tests
end
end UnitEarlyStep2
end
