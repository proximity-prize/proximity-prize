import ProximityPrize.SubmissionLower.Proof06
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof06
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Shape InBox Row OrderAt extend embed)
open K1_13_6 (GenericField GeoField GeoJets markIdeal toGeneric cycleLength)
open Part26
open Koala6978.Jet4.AlgGeo (cycleWeight cycleLength_pos bezout_proper_cut
  k1_p_prime VanishesTo hasseDeriv multiOrder hasseDeriv_map
  mem_support_hasseDeriv orderAt_hasseDeriv)
open Koala6978.Jet4.Subcase2bCore (MemSymbolicPower shape4)
open Koala6978.Jet4.Subcase2b (genToGeo genToGeo_injective support_genToGeo
  isRelPrime_genToGeo height_comap_genToGeo_eq orderAtPrimeGen0
  orderAtPrimeGen0_of_isPrime orderAtPrimeGen_zero_of_not_mem
  orderAtPrimeGen_ge_of_mem_symPow orderAtPrimeGen_mul toGen shape4_toGen
  genToGeo_comp_toGen)
open Koala6978.Jet4.Subcase2bRoute (exists_sep_pair_of_height_two
  formallySmooth_residueField_of_height_two mem_symPow_comap_of_vanishesTo)
open Koala6977.HigherDetect (PrimeCases)
open scoped BigOperators Classical

local instance : Fact (Nat.Prime K1.p) := ⟨k1_p_prime⟩
local instance : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
local instance : CharP (Polynomial Geom) K1.p :=
  charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
local instance : CharP GenericField K1.p :=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance : Infinite GenericField :=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {g q : NativeJets} {P : Surface}
variable {Γ : Labels} {s : Messages} {f : NativeJets} {b j e : ℕ}

private theorem rule93 (D : JetDerivation) : ProductRule D.toAddMonoidHom := by
  intro x y
  change D (x*y) = D x*y + x*D y
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,add_comm]

/-- At a component of length one the top polar and the row are independent.
     Thus tangency to the row still differentiates strictly along the prime. -/
theorem transverse93 (pair:Pair g (pderiv 3 g))
    (h:(Ideal.span {g,pderiv 3 g}).IsMinimalPrime P)
    (one:mult g (pderiv 3 g) P = 1) (hf:f ∈ P) (hs:pderiv 3 f ∉ P) :
    ∃ i:Fin 4,¬ Stable (tangent g i).toAddMonoidHom P:=by
  letI:=h.isPrime
  have mg:g ∈ P:=h.le (Ideal.subset_span (by simp))
  have md:pderiv 3 g ∈ P:=h.le (Ideal.subset_span (by simp))
  have inst (D:JetDerivation) (unst:¬ Stable D.toAddMonoidHom P):
      D g ∉ P ∨ D (pderiv 3 g) ∉ P:=by
    obtain ⟨k,hk,out⟩:=nonstable_pair h.isPrime (pair.length_eq h)
      (length_guard ((pair.bounded h).trans pair.small)) (rule93 D) unst
    have: k=0 ∨ k=1:=by omega
    rcases this with rfl|rfl
    · exact (out.elim (fun n=>n mg) (fun n=>n md)).elim
    exact out
  have hd:pderiv 3 (pderiv 3 g) ∉ P:=
    (inst (pderiv 3) (fun st=>hs (st _ hf))).resolve_left (fun h=>h md)
  obtain ⟨«Z»,hz,he⟩:=exists_lift h.isPrime
  have lift:=pair.lift h hz he
  have proper (d:NativeJets) (hd:d ∉ P):¬ pderiv 3 g ∣ d*g:=
    fun hv=>hd (P.mem_of_dvd (pair.proper.symm.dvd_of_dvd_mul_right hv) md)
  obtain ⟨i,x,hx,out⟩:=Part25.exists_direction md mg hd proper lift.smooth
  have unst : ¬ Stable (tangent (pderiv 3 g) i).toAddMonoidHom P :=by
    intro st
    have hm : tangent (pderiv 3 g) i x ∈ P:=st _ hx
    rw [tangent_apply,←Part25.implicit_apply] at hm
    exact out hm
  have hi:pderiv i g ∉ P:=by
    intro bad
    rcases inst _ unst with c|c
    · exact c (by rw [tangent_apply]; exact P.sub_mem (P.mul_mem_left _ bad) (P.mul_mem_left _ md))
    · exact c (by rw [tangent_chart]; exact P.zero_mem)
  refine ⟨i,fun st=>?_⟩
  have he:tangent g i f ∈ P:=st _ hf
  rw [tangent_apply] at he
  have hprod:pderiv i g * pderiv 3 f ∈ P:=by
    have z:=P.sub_mem (P.mul_mem_right (pderiv i f) md) he
    rwa [sub_sub_cancel] at z
  exact (h.isPrime.mem_or_mem hprod).elim hi hs


/-- A cheap singular component either has a tangent cut of length at least
eight, or uses a substantial fraction of the companion's length. -/
theorem move93 (pair:Pair g (pderiv 3 g))
    (h:(Ideal.span {g,pderiv 3 g}).IsMinimalPrime P)
    (one:mult g (pderiv 3 g) P = 1) (hf:f ∈ P) (hs:pderiv 3 f ∉ P)
    (sl:Slope g b j) (qp:RegularPair g q Γ s e) (he:90 ≤ e):
    Cut f P Γ s b (j+1) (q0 b j) 8 ∨
    ((Ideal.span {g,q}).IsMinimalPrime P ∧ e < 4*mult g q P):=by
  have mg:g ∈ P:=h.le (Ideal.subset_span (by simp))
  obtain ⟨i,unst⟩:=transverse93 pair h one hf hs
  have route : (∃ k,4*k ≤ e ∧ ((tangent g i)^[k] q) ∉ P) ∨
      ((Ideal.span {g,q}).IsMinimalPrime P ∧ e < 4*mult g q P):=by
    by_cases inq : q∈P
    · have hp:=pair.rechart h qp.toPair mg inq
      by_cases fee: e < 4*mult g q P
      · exact Or.inr ⟨hp,fee⟩
      obtain ⟨k,_,kle,out⟩:=qp.toPair.nonstable hp (rule93 (tangent g i))
        (tangent_chart g i) unst
      exact Or.inl ⟨k,by omega,out⟩
    exact Or.inl ⟨0,by omega,inq⟩
  rcases route with ⟨k,kle,out⟩|done
  · have lower:=q0_lower sl.pos sl.cap j
    have hc:0 ≤ q0 b j:=by linarith only [lower]
    left
    refine ⟨_,e-k,_,out,by omega,by positivity,sl.tangent qp.box i k,?_,?_⟩
    · have fee : (8:ℚ)+k ≤ ((e-k:ℕ):ℚ):=by exact_mod_cast (show 8+k ≤ e-k by omega)
      linarith only [mul_le_mul_of_nonneg_left fee hc,mul_le_mul_of_nonneg_right lower
        (Nat.cast_nonneg (α:=ℚ) k),Nat.cast_nonneg (α:=ℚ) k]
    intro γ hγ _ _
    have cut:=iterate_contact (M:=point s γ) (x:=q) (tangent g i) (tangent_chart g i) k (e-k)
      (by rw [Nat.sub_add_cancel (by omega : k ≤ e)]; exact Ideal.mem_sup_left (qp.contact γ hγ))
    exact (show contact (point s γ) g (e-k) ≤ point s γ^(e-k) ⊔ P from
      sup_le_sup le_rfl ((Ideal.span_singleton_le_iff_mem P).mpr mg)) cut
  exact Or.inr done


variable {n : ℕ} {x : NativeJets} {J:Part41.Columns} {U:Rows}

private theorem fits_bank93 (hb : 0 < b) (j : ℕ) (hq : InBox (shape4 q) Part41.bank) :
    Part25.FitsSlope q b (j+1) (q0 b j) :=
  Part25.fits_regular hb (by rw [weightedTotalDegree_one]; exact hq.1) hq.2.1

private theorem fits_step93 {x y : NativeJets} {c : ℚ} (h : Part25.FitsSlope x b j c)
    (h₁ : weightedTotalDegree 1 y ≤ weightedTotalDegree 1 x + 2*n*b)
    (h₂ : weightedTotalDegree Fin.val y ≤ weightedTotalDegree Fin.val x + 2*n*j) :
    Part25.FitsSlope y b j (c + 2*n) := by
  have aux {a d r : ℕ} (hd : (d : ℚ) ≤ c*r) (ha : a ≤ d + 2*n*r) :
      (a : ℚ) ≤ (c+2*n)*r := by
    have h' : (a : ℚ) ≤ d + 2*(n : ℚ)*r := by exact_mod_cast ha
    linarith only [hd,h']
  exact ⟨aux h.1 h₁, aux h.2 h₂⟩

private theorem cost_one93 (hn : 1 ≤ n) {c : ℚ} (hc : 89 ≤ c) :
    8*(1 + 2*(n : ℚ)) ≤ c*n := by
  have ht : (1 : ℚ) ≤ n := by exact_mod_cast hn
  linarith only [ht,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)]

private theorem Slope.flow_one93 (w : Slope f b j) (wx : Slope x b j)
    {k : ℕ} (hk : k ≤ n) : Part25.FitsSlope ((flow f)^[k] x) b (j+1) (1 + 2*n) := by
  have h : Part25.FitsSlope x b (j+1) 1 := by
    unfold Part25.FitsSlope
    rw [one_mul,one_mul]
    exact ⟨Nat.cast_le.mpr wx.total,Nat.cast_le.mpr wx.index⟩
  apply fits_step93 h
  · exact (flow_weight 1 (fun _ => w.pos) w.total x k).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) _)
  · exact (flow_weight Fin.val (fun i => (Nat.le_of_lt_succ i.isLt).trans w.top)
      w.index x k).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) _)

private theorem direct_cut93 (w : Slope f b j) (wx : Slope x b j) (hf : f ∈ P)
    (hx : x ∈ P) {k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) (hout : (flow f)^[k] x ∉ P) :
    Cut f P Γ s b (j+1) (q0 b j*n) 8 := by
  refine ⟨_,1,_,hout,by decide,?_,w.flow_one93 wx hk,?_,?_⟩
  · positivity
  · rw [Nat.cast_one, mul_one]
    exact cost_one93 hn (by linarith only [q0_lower w.pos w.cap j])
  · intro γ _ hp _
    exact Ideal.mem_sup_left (stable_iterate (flow_mul f) (flow_mark (hp hf))
      (by rw [pow_one]; exact hp hx) k)

/-- Singular payment at the original length n. The derivative used for
a split has order n' from the different pair (f,g). In particular the
proof does not multiply n and n' in the cost of the cutter. -/
theorem Source.strong93 (H : Source J U Γ s) (w : Slope g b j) (wf : Slope f b j)
    (hg : Irreducible g) (ht : 0 < g.degreeOf 3)
    (hm : (Ideal.span {g,pderiv 3 g}).IsMinimalPrime P)
    (alt : Pair f g) (ha : (Ideal.span {f,g}).IsMinimalPrime P) (hs : pderiv 3 f ∉ P) (two:2 ≤ mult g (pderiv 3 g) P) :
    Cut f P Γ s b (j+1) (q0 b j * mult g (pderiv 3 g) P) 8 ∨
      (Stable (flow f) P ∧ Survivor U P) := by
  letI := hm.isPrime
  have pair := (w.pair_derivative hg ht).1
  have hn := pair.positive hm
  have hf : f ∈ P := ha.le (Ideal.subset_span (by simp))
  have h0 : g ∈ P := hm.le (Ideal.subset_span (by simp))
  have h1 : pderiv 3 g ∈ P := hm.le (Ideal.subset_span (by simp))
  by_cases stable : Stable (flow f) P
  · obtain ⟨«Z»,i,a,_,hn',_,hout,br⟩ := alt.actual_dichotomy ha hs
    have hc := q0_lower w.pos w.cap j
    have hc0 : 0 ≤ q0 b j := by linarith only [hc]
    have hnq : (1 : ℚ) ≤ mult g (pderiv 3 g) P := by exact_mod_cast hn
    have big := le_mul_of_one_le_right hc0 hnq
    rcases br with nonsplit | split
    · by_cases keep : Retains U P
      · exact Or.inr ⟨stable,«Z»,a,nonsplit,keep⟩
      obtain ⟨x,hx,_,hb,hM,_⟩ := H.failed a keep
      exact Or.inl ⟨x,4,_,hx,by decide,hc0,fits_bank93 w.pos j hb,
        by
          have hw:(2:ℚ) ≤ mult g (pderiv 3 g) P:=by exact_mod_cast two
          push_cast;linarith only [mul_le_mul_of_nonneg_left hw hc0],fun γ hγ _ _ => Ideal.mem_sup_left (hM γ hγ)⟩
    left
    have hw : Part25.FitsSlope g b (j+1) 1 := by
      unfold Part25.FitsSlope
      rw [one_mul,one_mul]
      exact ⟨Nat.cast_le.mpr w.total,Nat.cast_le.mpr w.index⟩
    refine ⟨_,mult f g P,1+2*(mult f g P : ℚ),hout,hn',by positivity,?_,
      (cost_one93 hn' (by linarith only [hc])).trans (mul_le_mul_of_nonneg_right big (Nat.cast_nonneg _)),
      fun γ _ hp hfac => split_contact a hf split hp hfac⟩
    apply fits_step93 hw
    · exact (split.weight 1).trans
        (Nat.add_le_add_left (Nat.mul_le_mul (by omega) wf.total) _)
    · exact (split.weight Fin.val).trans
        (Nat.add_le_add_left (Nat.mul_le_mul (by omega) wf.index) _)
  obtain ⟨k,hk,cut⟩ := nonstable_pair hm.isPrime (pair.length_eq hm)
    (length_guard ((pair.bounded hm).trans pair.small)) (flow_mul f) stable
  left
  rcases cut with cut | cut
  · exact direct_cut93 wf w hf h0 hk hn cut
  · have wd : Slope (pderiv 3 g) b j := ⟨w.pos,w.cap,w.top,
      (weightedTotalDegree_pderiv_le 1 3 g).trans w.total,
      (weightedTotalDegree_pderiv_le Fin.val 3 g).trans w.index⟩
    exact direct_cut93 wf wd hf h1 hk hn cut


end
end Koala6979.Proof06
