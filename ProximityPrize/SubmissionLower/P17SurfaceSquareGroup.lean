import ProximityPrize.SubmissionLower.P16Arc015
import ProximityPrize.SubmissionLower.P16Slateord7_8

section PartP16SurfaceSquare
set_option linter.all false
set_option Elab.async false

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

/-- Fold the square into two labelled copies of the triangle. Retaining
the label makes this an injection even along the boundary. -/
theorem triangle (hs : IsLowerSet S) (hn : 4*c+q ≤ n) :
    (tags S n c).card*(q+1)^2 ≤ 2*{e : Indices | e ∈ S ∧ e.degree ≤ n}.ncard := by
  let f : (↥(tags S n c) × Fin (q+1) × Fin (q+1)) → Bool × Indices := fun v =>
    if v.2.1.val + v.2.2.val ≤ q then (true,row v.1 v.2.1.val v.2.2.val)
    else (false,row v.1 (q-v.2.1.val) (q-v.2.2.val))
  have hf : Function.Injective f := by
    rintro ⟨p,x,y⟩ ⟨p',x',y'⟩ h
    simp only [f] at h
    split_ifs at h <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      true_and,false_and] at h
    · obtain ⟨hp,hx,hy⟩ := unique p p' h
      exact Prod.ext hp (Prod.ext (Fin.ext hx) (Fin.ext hy))
    obtain ⟨hp,hx,hy⟩ := unique p p' h
    exact Prod.ext hp (Prod.ext (Fin.ext (show x.val = x'.val by omega)) (Fin.ext (show y.val = y'.val by omega)))
  have good (p : ↥(tags S n c)) (x y : ℕ) (h : x+y≤q) :
      row p x y ∈ S ∧ (row p x y).degree ≤ n := by
    refine ⟨hs ?_ (tag.mp p.property).2.2.2,(degree_bound p x y).trans (by omega)⟩
    intro b
    change row p x y b ≤ _
    rw [row,at_slot,at_slot]
    split_ifs <;> omega
  have hsub : Set.range f ⊆ (Set.univ : Set Bool) ×ˢ {e : Indices | e ∈ S ∧ e.degree ≤ n} := by
    rintro _ ⟨⟨p,x,y⟩,rfl⟩
    simp only [f]
    split
    · exact ⟨Set.mem_univ _,good _ _ _ (by omega)⟩
    exact ⟨Set.mem_univ _,good _ _ _ (by omega)⟩
  have hfin : {e : Indices | e ∈ S ∧ e.degree ≤ n}.Finite :=
    (Finsupp.finite_of_degree_le n).subset (fun _ h => h.2)
  have hc := Set.ncard_le_ncard hsub (Set.finite_univ.prod hfin)
  rw [Set.ncard_range_of_injective hf, Set.ncard_prod,Set.ncard_univ] at hc
  simpa only [Nat.card_eq_fintype_card,Fintype.card_bool,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe,pow_two] using hc



theorem lower (hd : dim I = 2) (hc : 0 < c) (hn : 4*c+q ≤ n)
    (ha : 2*((c:ℚ)-1) < affineDegree I) :
    c*(q+1)^2 ≤ 2*affineHilbertFunction I n := by
  rw [affineHilbertFunction_eq_standard_count]
  exact (Nat.mul_le_mul_right _ (floor hd hc (by omega : 0 < n) ha)).trans
    (triangle (MonomialOrder.degLex.isLowerSet_standardExponents I) hn)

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

theorem square_window {a b : ℚ} (ha : 0 < a) (ha' : a ≤ 159300)
    (hb : 40000 ≤ b) (hv : 50 ≤ v)
    (ht : (b ≤ 69000*a ∧ 76 ≤ v) ∨ (a ≤ 118800 ∧ b ≤ 52000*a)) :
    ∃ n c q k j : ℕ, 3*n ≤ k*(min 76 v) ∧ k+j ≤ 37500 ∧ 0 < c ∧ 4*c+q ≤ n ∧
      2*((c:ℚ)-1) < a ∧ (n:ℚ)*a < j*b ∧ 2*((n:ℚ)*b+1) < c*((q:ℚ)+1)^2 := by
  let m := ⌈a/2⌉₊
  have hm : a/2 ≤ (m:ℚ) := Nat.le_ceil _
  have hx : 2*((m:ℚ)-1) < a := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ a/2)
    change (m:ℚ) < _ at this
    linarith
  have hu : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hl : m ≤ 79650 := Nat.ceil_le.mpr (by push_cast;linarith)
  by_cases hhi : 1000*a ≤ b
  · rcases ht with ⟨hh,hv'⟩|⟨hh,hb'⟩
    · refine ⟨912000,m,590000,36000,1300,by omega,by decide,hu,by omega,hx,?_,?_⟩
      · push_cast;linarith
      push_cast;linarith
    · have hq : m ≤ 59400 := Nat.ceil_le.mpr (by push_cast;linarith)
      refine ⟨600000,m,362000,36000,1300,by omega,by decide,hu,by omega,hx,?_,?_⟩
      · push_cast;linarith
      push_cast;linarith
  let t := min 10000 ⌊1450*b/a⌋₊
  have ht : t ≤ 10000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 1450*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 360 ≤ (t:ℚ) := by
    have hh : (360:ℚ) ≤ 1450*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 360 ≤ 10000) (Nat.le_floor hh))
  have hm' : b+1 < 2*(t:ℚ)*m ∧ b+1 < 2*(t:ℚ)*t := by
    have hh₀ := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 10000 ⌊1450*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 10000 := by rw [show t = 10000 from min_eq_left hh];norm_num
      rw [he] at hh₀ ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (1450*b/a))
    rw [show ⌊1450*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  have ht' : 360 ≤ t := by exact_mod_cast hlo
  refine ⟨18*t,min m t,12*t,10800,26700,by omega,by decide,by omega,by omega,?_,?_,?_⟩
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
  have h₄ : (0:ℚ) ≤ (t:ℚ)^2*(min m t:ℕ) := by positivity
  linarith only [hlo,h₁,h₂,h₃,h₄]

theorem square_tangent [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I)
    (ha : affineDegree I ≤ 159300)
    (hz : 40000 ≤ affineDegree P) (hx : (affineDegree P ≤ 69000*affineDegree I ∧ 76 ≤ v) ∨
      (affineDegree I ≤ 118800 ∧ affineDegree P ≤ 52000*affineDegree I))
    (hs : 76 ≤ s) (hv : 50 ≤ v) (hf : 37500 ≤ r) : Tangent D P := by
  obtain ⟨n,c,q,k,j₁,hn,hkj,hc',hn',hm,ht',hspace⟩ :=
    square_window (affineDegree_pos hi.ne_top) ha hz hv hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 < (affineHilbertFunction I n:ℚ) := by
    have hh : (c:ℚ)*((q:ℚ)+1)^2 ≤ 2*(affineHilbertFunction I n:ℚ) := by
      exact_mod_cast Footprint.lower hd hc' hn' hm
    linarith only [hspace,hh]
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  obtain ⟨L,hg,hg',hdg⟩ := shrink_four hip (Nat.cast_lt.mp (hsmall.trans_lt hlarge))
  have hcost : Tariff B s v L k := by
    have hk : 3*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k (by omega))
    have hk' : 3*n ≤ k*v := hn.trans (Nat.mul_le_mul_left k (by omega))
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
    (hs : 76 ≤ s) (hv : 50 ≤ v) (hf : 37500 ≤ r) (hl : l ≤ r)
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
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75367)
    (hs : 76 ≤ s) (hv : 50 ≤ v₀) (hs' : s ≤ 588) (hl : l ≤ 22000)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 159300) (extra : v₀ < 76 → s ≤ 438 ∧ affineDegree G ≤ 118800) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 295)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G)
    (hstill : Still (M.differential d) D (646*(r.x-18837)) (M.check d b ι u n r.x)) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  change b.d ≤ 18837 at hb
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  change r.wt b.d < r.surface * (r.x - 18837) at hc'
  generalize hδ : (18837:ℕ) = δ at hc' hb hstill
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  have hlen : 646*t < 2130706433 := by unfold t;omega
  have hw : r.wt b.d ≤ 75367*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  refine ⟨by simpa using hstill 0 (by omega),?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.graph_tangent_small hc hz hs hv (by decide) (by omega) hjet.values
  let budget : ℕ := if 76 ≤ v₀ then 69000 else 52000
  by_cases hmid : affineDegree D ≤ budget*affineDegree G
  · exact h.square_tangent hc hp hd hle ht hgd
      (le_of_not_ge hz) (by
        unfold budget at hmid
        split at hmid
        · exact Or.inl ⟨by simpa using hmid,by omega⟩
        exact Or.inr ⟨(extra (by omega)).2,by simpa using hmid⟩) hs hv (by decide)
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ 646*t*budget := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    by_cases h : 76 ≤ v₀
    · rw [show budget = 69000 by simp [budget,h]]
      exact (total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
    rw [show budget = 52000 by simp [budget,h]]
    exact (total_of_cap hh).trans ((Nat.mul_le_mul hw (extra (by omega)).1).trans (by omega))
  calc
    _ ≤ ((646*t*budget:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = ((646*t:ℕ):ℚ)*(budget*affineDegree G) := by push_cast;ring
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
    (hsp : (scalarMotion d R).Small B₀.T 251)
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
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD (by rw [scalar_rate,map_mul])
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
      (fun i hi' => by rw [hi];omega) (by decide : 0 < 251) hlaw hR hcut h.dim_eq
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
    (hmax : r.surface ≤ 75367) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 76 ≤ s) (hv : 50 ≤ v₀) (hs' : s ≤ 588)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 159300) (extra : v₀ < 76 → s ≤ 438 ∧ affineDegree G ≤ 118800)
    {M : Motion E Coord} (h₀ : M.value = 0)
    (ht : Tangent (M.differential d) G)
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hm : ∀ z ∈ T, M.Regular d (j₀ z))
    (hM : Normal d M) (hcros : Parallel d G M (scalarMotion d R))
    (hsp : (scalarMotion d R).Small B₀.T 251)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 295)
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
    (hstill : Still (M.differential d) D (646*(r.x-18837))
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
  obtain ⟨hc,hc'⟩ := h.graph_long hj h₀ (fun z hz => hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd extra hle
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
    (hp : 10000 < p) (hr : 20000 ≤ m)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 295)
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 540 ∧ ∀ z ∈ T, eval (j z) F = 0) :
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
  have h₁ : (Q.totalDegree:ℚ) ≤ 295 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 540 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]


theorem Heavy.graph_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 10000 < p)
    (hr : 20000 ≤ m)
    {M : Motion E Coord} (hQ : Law Q 3 b w)
    (h₁ : M.Small B.S s) (h₂ : M.Small B.T v) (hx : ∀ z ∈ T, M.Regular d (j z))
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 295)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 295)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 540 ∧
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
the old curve estimate. The preliminary tangency test costs 20000 on this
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
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 295) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 295 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,1180,1150000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (295*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.graph_short (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 295) :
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
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) 20000
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 251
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
  have h₁ : (2:ℚ) ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity)]
    have := hr.bounds.2.2.2.1
    exact_mod_cast (show 2*l ≤ r.c+1 by omega)
  have h₂ : (1:ℚ)/2 ≤ (20000:ℚ)/l := by
    rw [le_div_iff₀ (by positivity)]
    have h₃ : (l:ℚ) ≤ 22000 := by exact_mod_cast ht
    linarith
  have hm := h.heavy.moving (show (1:ℚ) ≤ _ from le_trans (by norm_num : (1:ℚ) ≤ 2*(1/2))
    (mul_le_mul h₁ h₂ (by norm_num) (by positivity))) h.jets.values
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
    (hc : 95000 ≤ c) (hr : 20000 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    180000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (20000:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (1620000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*20000*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 1620000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem GraphStable.closed (h : GraphStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 50 ≤ v₀) (hl : l ≤ 22000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht : 20000 ≤ 20000 := by decide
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
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*(251:ℚ)*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide : 0 < 251) h.law hR hcut h.heavy.dim_eq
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
    (b:=180000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hv' : (50:ℚ)*L ≤ v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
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
    (he : Speeds B l s v) (hs : 76 ≤ s) (hmax : s ≤ 588) (hv : 50 ≤ v)
    (hq : Prime Q) (ha : 3 ∈ Q.vars) (hl : Law Q 3 b w)
    (hb : 188 ≤ s) (hb' : b ≤ 295) (hw : w ≤ 128) (hwv : 50 ≤ v)
    (mode : (2*(b-1) ≤ s ∧ 2*(w-3)+1 ≤ v) ∨ (444 ≤ s ∧ 193 ≤ v))
    (hF : F ∉ Ideal.span {Q}) (hF' : F.totalDegree ≤ 540) (hfw : WeightCap Fin.val 235 F)
    (hqp : Q ∈ P) (hfp : F ∈ P) :
    ∃ L ∉ P, Tariff B s v L 161 ∧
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
  change (roll E 3 F).natDegree * 3 ≤ 235 at h₂
  have hfull : Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 161 := by
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 78 by omega)
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 78 by omega)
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
  have hw' : weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a) ≤ 161*v :=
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
end PartP16SurfaceSquare

section PartP16PoleBounds
set_option linter.all false
set_option Elab.async false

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
    (V : ℕ → Poly E) (W₀ : ℕ := 46) : Prop where
  live : ∃ i : ℕ, 0 < i ∧ i < 9 ∧ V i ≠ 0
  ordinary : ∀ i < 9, (V i).totalDegree ≤ 97
  index : ∀ i < 9, WeightCap Fin.val (W₀-3*i) (V i)
  value : ∀ z ∈ T, (∑ i ∈ range 9, (-d (y₀ z 3))^i * eval (y₀ z) (V i)) = 0

def Budget (B : Box J) (l s v c : ℕ) (d : Derivation ℤ E E) (y₀ : K → J → E)
    (T : Finset K) : Prop :=
  (270 ≤ c ∧ (v = 50 → 280 ≤ c)) ∨ (48500 ≤ c*s ∧ ∃ W₀, 46 ≤ W₀ ∧ 500*W₀ ≤ c*v ∧ ∃ V, Extra d y₀ T V W₀)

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
    (hm : 12000 ≤ m) (hs : s ≤ 588)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime] :
    (∑ i ∈ range 9,pole Q ^ i * up Q (V i)) = 0 := by
  let G := fun i : ℕ => num d R ^ i * sep R ^ (8-i) * V i
  have hd : (num d R).totalDegree ≤ 295 := (total_of_cap (hz.num_bounds d).1).trans (by omega)
  have hd' : (sep R).totalDegree ≤ 295 := (total_of_cap hz.sep_bounds.1).trans (by omega)
  have hx : (∑ i ∈ range 9,G i).totalDegree ≤ 2457 := by
    refine totalDegree_finsetSum_le fun i hi => ?_
    have hi' := mem_range.mp hi
    have hu := h.ordinary i hi'
    have h₁ := (totalDegree_pow (num d R) i).trans (Nat.mul_le_mul_left i hd)
    have h₂ := (totalDegree_pow (sep R) (8-i)).trans (Nat.mul_le_mul_left _ hd')
    unfold G
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add h₁ h₂)) hu).trans
      (by omega))
  have hg : (∑ i ∈ range 9,G i) ∈ base Q := by
    apply hh.contains (he.ordinary_charge _) (t:=1) (by decide) (by omega)
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sum]
    convert congrArg (fun t => t * eval (y₀ z) (sep R)^8) (h.value z hz) |>.trans (zero_mul _) using 1
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hu := mem_range.mp hi
    simp only [G,map_mul,map_pow,regular_num (hreg z hz),mul_pow]
    conv_rhs => rhs;rw [show 8=i+(8-i) by omega,pow_add]
    ring
  have hp : up Q (∑ i ∈ range 9,G i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
  apply mul_left_cancel₀ (pow_ne_zero 8 hr.nonzero)
  rw [mul_zero,mul_sum,←hp]
  simp only [up,map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hu := mem_range.mp hi
  change _ = up Q (num d R ^ i * sep R ^ (8-i) * V i)
  have ht : up Q (num d R ^ i * sep R ^ (8-i) * V i) =
      up Q (num d R)^i * up Q (sep R)^(8-i) * up Q (V i) := by simp only [up,map_mul,map_pow]
  rw [ht,←hr.graph,mul_pow]
  change up Q (sep R)^8 * (pole Q ^ i * up Q (V i)) = _
  conv_lhs => lhs;rw [show 8=i+(8-i) by omega,pow_add]
  ring

theorem reduce_sum {f : ℕ → Ext E ⧸ Q}
    (hh : ∀ i < 9,f i ∈ level B l Q c) (hl : ∃ i < 9,f i ≠ 0)
    (h : (∑ i ∈ range 9,pole Q ^ i * f i) = 0) : Relation B l Q c := by
  let L := (range 9).filter (fun i => f i ≠ 0)
  obtain ⟨i,hi,hl⟩ := hl
  have hn : L.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hl⟩⟩
  let q := L.max' hn
  obtain ⟨hq,hne⟩ := mem_filter.mp (max'_mem L hn)
  change f q ≠ 0 at hne
  have hq' : q < 9 := mem_range.mp hq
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

theorem low_index (hw₀ : 46 ≤ W₀) {i : J} (h : active F i) (hw : WeightCap Fin.val (W₀-3) F) :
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

theorem low_driver [CharP E 2130706433] (hw₀ : 46 ≤ W₀) (h : Extra d y₀ T V W₀)
    (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 12000 ≤ m) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : ∀ i < 9, up Q (V i) = 0) :
    ∃ F, Law F 3 97 (W₀-1) ∧ F ∈ base Q ∧ pderiv 3 F ∉ base Q := by
  obtain ⟨i,hi,hi',hv⟩ := h.live
  have h₀ : V i ∈ base Q := show inc E (V i) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp (hz i hi')
  have hn := has_variable hh.prime.ne_top h₀ hv
  let a := (V i).vars.max' hn
  have ha : a ∈ (V i).vars := max'_mem _ _
  have hx : active (V i) a := fun _ h => le_max' _ _ h
  have hlaw : Law (V i) a 97 (W₀-4+a.val) :=
    ⟨h.ordinary i hi',low_index hw₀ hx ((h.index i hi').mono (by omega)),hx⟩
  obtain ⟨G,k',t,hG,_,h₁,h₂,h₃,h₄⟩ :=
    hlaw.trace ha (Derived.base (d:=d) (H:=V i)) (by decide : 97 < 2130706433) hh.prime.ne_top h₀
  obtain ⟨F,z,hF,hF',_,hmem,hunk⟩ := hh.prolonged he hj (by omega) hG h₂ h₃ h₄
  exact ⟨F,⟨hF.ordinary,hF.index.mono (by omega),hF.upper⟩,hmem,hunk⟩

theorem second_relation (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 12000 ≤ m) (hs : s ≤ 588) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime]
    (hs' : 48500 ≤ c*s) (hw₀ : 46 ≤ W₀) (hv' : 500*W₀ ≤ c*v)
    (hf : Law F 3 97 (W₀-1)) (hf' : F ∈ base Q) (hp : pderiv 3 F ∉ base Q) :
    Relation B l Q c := by
  have ho : WeightCap (fun _ => 1) 97 F := WeightCap.of_total hf.ordinary
  have hx : WeightCap (fun _ => 1) 97 (shift3 d F) :=
    dr_cap (n:=97) (c:=0) d _ _ WeightCap.one (after_one 3) ho
  have hy : WeightCap Fin.val W₀ (shift3 d F) := by
    rw [show W₀ = W₀-1+1 by omega]
    exact dr_cap (n:=W₀-1) (c:=1) d _ _
      (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) hf.index
  have h₀ : up Q (pderiv 3 F) ∈ level B l Q c :=
    level_of_cap he (ho.pd 3) (hf.index.pd 3) (by omega) (by omega)
  have h₁ : up Q (shift3 d F) ∈ level B l Q c :=
    level_of_cap he hx hy hs' hv'
  refine simple_relation h₀ h₁ (fun e => hp (show inc E (pderiv 3 F) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp e)) ?_
  have hd : (num d R).totalDegree ≤ 295 := (total_of_cap (hz.num_bounds d).1).trans (by omega)
  have hd' : (sep R).totalDegree ≤ 295 := (total_of_cap hz.sep_bounds.1).trans (by omega)
  let H := num d R * pderiv 3 F - sep R * shift3 d F
  have hb : H.totalDegree ≤ 392 := by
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
    (hm : 12000 ≤ m) (hs : s ≤ 588) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime]
    (hs₀ : 76 ≤ s) (hv₀ : v=50 ∨ v=76 ∨ 95 ≤ v) :
    Relation B l Q c := by
  rcases h with ha|⟨hs',W₀,hw₀,hv',V,h⟩
  · have h₀ : 270 ≤ c := ha.1
    have h₁ : 500*(s/2+1) ≤ c*s := by
      exact (show 500*(s/2+1) ≤ 270*s by omega).trans (Nat.mul_le_mul_right _ h₀)
    have h₂ : 500*((v+1)/2+3) ≤ c*v := by
      by_cases h : v=50
      · exact (show 500*((v+1)/2+3) ≤ 280*v by omega).trans (Nat.mul_le_mul_right _ (ha.2 h))
      exact (show 500*((v+1)/2+3) ≤ 270*v by omega).trans (Nat.mul_le_mul_right _ h₀)
    exact simple_relation (level_of_cap he hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega))
      (level_of_cap he (hz.num_bounds d).1 (hz.num_bounds d).2 h₁ h₂) hr.nonzero hr.graph
  by_cases hl : ∃ i < 9,up Q (V i) ≠ 0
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

theorem graph_costs {δ₁ : ℕ} (hδ : 108 ≤ δ₁) {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117820) :
    ((r.c+1:ℚ)/l)*(20000/l) ≤ (1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2 ∧
    (1466900000+8708000*(δ₁:ℚ))/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(161/l) ≤ (1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2 ∧
    (1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(2/l) ≤ (1486200000+8708000*(δ₁:ℚ))/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117820 := by exact_mod_cast hc
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  all_goals have hδ' : (108:ℚ) ≤ δ₁ := by exact_mod_cast hδ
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
    ¬ Cap (load G T j₀ (fun _ => 1)) 2 (((1466900000+8708000*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
    ∃ D, G ≤ D ∧ Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500 ∧
      Still ((Pole.mover d R).differential d) D (646*(r.x-18837))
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
    (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=50 ∨ v=76 ∨ 95 ≤ v)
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
    (76013/(500*l:ℚ)) * (75367/(500*l:ℚ)) * y ≤ (1466900000+8708000*(δ₁:ℚ))/(l:ℚ)^2*x := by
  field_simp
  linarith only [hx,hy,mul_nonneg (Nat.cast_nonneg (α:=ℚ) δ₁) hx]

theorem cost_curve (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : 251*x ≤ y) :
    37500/(l:ℚ)*x ≤ 76013/(500*l:ℚ)*y := by
  field_simp
  linarith only [hx,hy]

theorem pay_surface (hl : 0 < l) (ht : n+1 ≤ 75367*t) :
    (76013/(500*l:ℚ))*(↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*
      ((76013/(500*l:ℚ))*(75367/(500*l:ℚ))) := by
  have hh : (↑(n+1):ℚ) ≤ 75367*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

theorem pay_curve (hl : 0 < l) (ht : n+1 ≤ 76013*t) :
    (↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*(76013/(500*l:ℚ)) := by
  have hh : (↑(n+1):ℚ) ≤ 76013*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive {δ₁ : ℕ} (hr : Relation B l Q δ₁) (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=50 ∨ v=76 ∨ 95 ≤ v)
    (h : Room B l Q (sep R) (num d R) (last R)) (hq : Q.IsPrime)
    (he : eqn (sep R) (num d R) ∈ Q)
    (hd : dim (base Q) = 2) (hq' : dim Q = 2)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F) (hne : F ∉ base Q)
    (ht : 0 < t) (ht' : n+1 ≤ 75367*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t)
    (hex : ¬ Cap (load (base Q) T j (fun _ => 1)) 2
      (((1466900000+8708000*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)) :
    ∃ P : Ideal (Ext E), Q ≤ P ∧ P.IsPrime ∧ dim P = 1 ∧
      ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((76013/(500*l:ℚ))*coeff (chart B hs.pos R) P 1) := by
  have hl := hs.pos
  by_contra! H
  have hu : RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
      (fun _ => 1) 1 (76013/(500*l:ℚ)) := H
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
    (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
  rw [graph_load he hD] at hc
  exact hex (cap_mono hc (fun _ => le_rfl) (cost_surface hl (coeff_nonneg hd.le) (h.upper hr hd hq')))

/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=50 ∨ v=76 ∨ 95 ≤ v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((76013/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
    (hh : Section d R (s/2) ((v+1)/2) e n F) (ht : 0 < t)
    (ht' : n+1 ≤ 76013*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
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
        ((76013/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)) :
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
theorem graph_cut {δ₁ : ℕ} (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=50 ∨ v=76 ∨ 95 ≤ v)
    (hr : r.Valid b.d) (hmax : r.surface ≤ 75367) (hn : 2*r.x ≤ n) :
    GraphCut δ₁ B j l s v d b ι u n r := by
  intro R G T hdata hp hd hsep hrel _hsite hD hreg hj hcheck hex
  obtain ⟨Q,hq,hbase,he⟩ := graph_exists hp hsep (num d R)
  rw [←hbase] at hsep hd hcheck hex
  have hd' := (graph_dimension hq he hsep).symm.trans hd
  have hh := room hs hs' hv hdata hsep he
  have ht : 0 < r.x-18837 := by
    obtain ⟨_,hx,_⟩ := hr.bounds
    omega
  have hcost : r.wt b.d + 1 ≤ 75367*(r.x-18837) :=
    ((show r.wt b.d < r.surface * (r.x - 18837) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
  generalize hδ : (18837:ℕ) = δ at ht hcost ⊢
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
  first : WeightCap (fun _ => 1) 228 F
  next : WeightCap Fin.val 100 F
  lead : WeightCap (fun _ => 1) 227 G
  endCap : WeightCap Fin.val 96 G

theorem Bounds.one (h : Bounds F G) (d : Derivation ℤ E E) (hb : 454 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=227) (b:=227) h.lead h.first le_rfl hb (by omega) (after_one 3)

theorem Bounds.idx (h : Bounds F G) (d : Derivation ℤ E E) (hb : 193 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=96) (b:=97) h.endCap (h.next.mono (by decide)) (by decide) hb
    ((show (0:Coord).val ≤ 193 by decide).trans hb) (after_index 3)

theorem Bounds.stream (h : Bounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 454 ≤ s) (hv : 193 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed (h : Bounds F G) (hc : Speeds B l s v) (hs : 454 ≤ s)
    (hv : 193 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem Bounds.curves [CharP E 2130706433] (h : Bounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 454 ≤ s) (hv : 193 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 227 96 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 227 < 2130706433)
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

theorem Bounds.data (h : Bounds F G) (hs : 454 ≤ s) (hv : 193 ≤ v) :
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

theorem Heavy.graph_parallel (h : Heavy B P T j s v l a 20000) (hs : Speeds B l s v)
    (hu : s ≤ 588) (hM : M.Small B.S s) (hN : N.Small B.S 588)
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
    {δ₁ : ℕ} (hδ : 108 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75367) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=50 ∨ v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 588) (tight : v₀ < 76 → s ≤ 438)
    (modeFee : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ (444 ≤ s ∧ 193 ≤ v₀))
    (graph : GraphCut δ₁ B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 20000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb' : b₀ ≤ 295) (hw : w₀ ≤ 128)
    {A₀ : Pole.Driver E} (hdata : Pole.Data A₀ (s/2) ((v₀+1)/2))
    (h₁ : (Pole.mover d A₀).Small B₀.S s) (h₂ : (Pole.mover d A₀).Small B₀.T v₀)
    (hm : ∀ z ∈ T, (Pole.mover d A₀).Regular d (j₀ z))
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 540) (hVw : WeightCap Fin.val 235 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    {b₁ : ℕ} (hLaw : Law R 3 b₁ w₁) (hb₁ : b₁ ≤ 295) (ha₁ : w₁ ≤ 128)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 (((1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117820 := by have := hr.tight; omega
  let M := Pole.mover d A₀
  have hM : Normal d M := Pole.mover_normal d A₀
  have h₀ : M.value = 0 := rfl
  have hD (z : K) (hz : z ∈ T) : eval (j₀ z) (Pole.sep A₀) ≠ 0 := by
    intro he'
    apply (hm z hz).unit
    change eval _ (Pole.sep A₀ * Pole.sep A₀) = 0
    rw [map_mul,he',zero_mul]
  have hs₁ : (scalarMotion d R).Small B₀.S 588 := by
    rw [he.first];exact hLaw.first (by decide) (by omega)
  have hs₂ : (scalarMotion d R).Small B₀.T 251 := by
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
    hU hi hu hs hb' hw (by omega) modeFee hV hVd hVw hU' hmem
  have hgd : affineDegree G ≤ 159300 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 295*540 ≤ 159300)
  have extra (h : v₀ < 76) : s ≤ 438 ∧ affineDegree G ≤ 118800 := by
    refine ⟨tight h,(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_⟩
    have small : U.totalDegree ≤ 220 := by have := tight h;exact hu.ordinary.trans (by omega)
    exact_mod_cast (Nat.mul_le_mul small hVd).trans (by decide : 220*540 ≤ 118800)
  have hpd := active_partial (hdeg.trans_lt (by decide : 295 < 2130706433)) hi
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
    exact hbudget.relation (by rw [hb];exact hh : Heavy B₀ (Pole.base Q) T j₀ s v₀ l ((r.c+1:ℚ)/l) 20000)
      he (by decide) hs' hjet.aligned hdata hm hr (by omega) hv
  obtain ⟨P,hle,htrace,hstill⟩ := graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD hrel
    (fun z hz => hh.sites z (hy hz)) (fun z hz => hD z (hy hz)) (fun z hz => hm z (hy hz)) hj hnc hex
  exact Trace.graph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd extra
    h₀ ht h₁ h₂ (fun z hz => hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill

end Pine71
end

-- SweepReduced

set_option maxHeartbeats 159300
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
    (hh : Heavy B₀ G T j₀ s v₀ l c 20000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 188 ≤ s) (hv : v₀=50 ∨ v₀=76 ∨ 95 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 295) (hw' : w₀ ≤ 128)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 454 ≤ s ∧ 193 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 295 ∧ a ≤ 128 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
  have small (R : MvPolynomial Coord E) (b₁ a : ℕ) (hf : Law R 3 b₁ a)
      (hb₁ : b₁ ≤ 295) (ha₁ : a ≤ 128) (hu₁ : 2*(b₁-1) ≤ s) (hv₁ : 2*(a-3)+1 ≤ v₀) (hmem : R ∈ G) (hunk : pderiv 3 R ∉ G)
      (hRk : ShortEq k R) :
      ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 295 ∧ a ≤ 128 ∧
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
    have hlaw : Law Y₀ i 227 96 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 227 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    exact small R 227 a hf (by decide) (by omega) (by omega) (by omega) hmem hunk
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
    {δ₁ : ℕ} (hδ : 108 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75367) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=50 ∨ v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 588) (tight : v₀ < 76 → s ≤ 438)
    (hu : Law U 3 b₀ w₀) (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 454 ≤ s ∧ 193 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 295) (hw' : w₀ ≤ 128) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 540 ∧ WeightCap Fin.val 235 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((1486200000+8708000*(δ₁:ℚ))/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117820 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.graph_costs (l:=l) hδ hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(20000/l)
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
  have hdir : (1485900000+8708000*(δ₁:ℚ))/(l:ℚ)^2 ≤ (1486200000+8708000*(δ₁:ℚ))/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 20000 :=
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
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 20000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  have modeFee : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ (444 ≤ s ∧ 193 ≤ v₀) := by
    rcases mode with h|⟨_,_,_,_,_,_,_,hs,hv,_⟩
    · exact Or.inl h
    exact Or.inr ⟨by omega,by omega⟩
  exact Trace.graph_trim hδ (hbudget.sub (hS.trans hW)) (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' tight modeFee
    (Pole.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
    hdata h₁ h₂ (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
    hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk

end Pine71
end
end UnitQuinticSurface
end PartP16PoleBounds
