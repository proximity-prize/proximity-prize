import ProximityPrize.SubmissionLower.Critical01

/-! Ordinary degree on the missed boundary. Minimize degree over all
physical rows on the prime. If no chart is regular, preservation by
the physical flow would force all four partial derivatives to vanish
on every minimizing row. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Row atJet extend)
open K1_13_6 (GenericField partialFlow coefficientDerivative separant)
open Part25 (nativeRow nativeMark)
open Join03 (Jets Surface)
open Koala6978.Jet4.Subcase2bCore (shape4)
open scoped Classical BigOperators

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom Polynomial.C_injective K1.p

variable {P:Surface} {b:ℕ} {F:Row 4} {f:Jets}

private theorem absent {i:Fin 4} (hd:F.totalDegree ≤ 346)
    (hz:pderiv i F = 0):F.degreeOf i = 0:=by
  by_contra hn
  have small:= (F.degreeOf_le_totalDegree i).trans_lt (hd.trans_lt (by decide:346 < K1.p))
  have nz: ((F.degreeOf i:ℕ):Polynomial Geom) ≠ 0:=fun h =>
    small.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((CharP.cast_eq_zero_iff _ K1.p _).mp h))
  exact pderiv_ne_zero_of_natCast_ne_zero i F nz hz

private theorem coeff_free {i:Fin 4} (h:F.degreeOf i = 0) :
    (coefficientDerivative F).degreeOf i = 0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  unfold coefficientDerivative at hm
  obtain ⟨u,hu,hmu⟩:=mem_biUnion.mp (MvPolynomial.support_sum hm)
  have e:m = u:=mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
  exact degreeOf_le_iff.mp h.le m (e.symm ▸ hu)

/-- Commuting a coordinate derivative past the physical flow. -/
private theorem previous (i:Fin 3) (h:F.degreeOf i.succ = 0)
    (hd:pderiv i.succ (partialFlow F) = 0):pderiv i.castSucc F = 0:=by
  let c:Row 4:=C (Polynomial.C ((i.val+1:ℕ):Geom))
  have hu:IsUnit c:=by
    have hn: ((i.val+1:ℕ):Geom) ≠ 0:=fun eq =>
      (show i.val+1 < K1.p from (Nat.succ_le_of_lt i.isLt).trans_lt (by decide)).not_ge
        (Nat.le_of_dvd (Nat.succ_pos i.val) ((CharP.cast_eq_zero_iff _ K1.p _).mp eq))
    exact ((isUnit_iff_ne_zero.mpr hn).map Polynomial.C).map C
  have hzero (k:Fin 3):pderiv i.succ (pderiv k.castSucc F) = 0:=
    pderiv_eq_zero_of_degreeOf_eq_zero
      (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans h.le))
  apply hu.mul_left_cancel
  rw [mul_zero,← hd,partialFlow,map_add,pderiv_eq_zero_of_degreeOf_eq_zero (coeff_free h),
    zero_add,map_sum,Finset.sum_eq_single i]
  · simp only [c,pderiv_mul,hzero,mul_zero,add_zero,pderiv_C,zero_mul,zero_add,
      pderiv_X_self,mul_one]
  · intro k _ hk
    have hne:k.succ ≠ i.succ:=fun e => hk (Fin.succ_inj.mp e)
    rw [pderiv_mul,hzero,mul_zero,add_zero,pderiv_mul,pderiv_C,zero_mul,zero_add,
      pderiv_X_of_ne hne,mul_zero,zero_mul]
  · simp

theorem native_degree (F:Row 4): (nativeRow F).totalDegree = F.totalDegree:=
  congrArg K1_13.Shape.b (Proof05.row_shape F)

private theorem flow_degree (F:Row 4): (partialFlow F).totalDegree ≤ F.totalDegree:=by
  have hw: ∀ m ∈ F.support,(F.coeff m).natDegree ≤
      F.support.sup (fun t => (F.coeff t).natDegree):=
    fun _ hm => Finset.le_sup (f:=fun t => (F.coeff t).natDegree) hm
  exact (Koala6978.Jet4.Subcase2bAncAux.partialFlow_xdeg_props
    (P:=F) le_rfl (le_refl (K1_13.indexDegree F)) hw).1

private theorem nonconstant (hp:P.IsPrime) (hf:nativeRow F ∈ P) (hn:F ≠ 0) :
    0 < F.totalDegree:=by
  by_contra! h
  have hzero: (nativeRow F).totalDegree = 0:=by rw [native_degree]; omega
  have he:=totalDegree_eq_zero_iff_eq_C.mp hzero
  have hc: (nativeRow F).coeff 0 ≠ 0:=fun e => Proof05.row_nonzero hn
    (he.trans (by rw [e,map_zero]))
  have hu:IsUnit (nativeRow F):=by
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  exact hp.ne_top (P.eq_top_of_isUnit_mem hf hu)

def UniversalCut (P:Surface) (b:ℕ):Prop:=
  ∃ x:Jets,x ∉ P ∧ x.totalDegree ≤ b ∧
    ∀ T:Polynomial Geom,P ≤ nativeMark T → x ∈ nativeMark T

def SimpleRow (P:Surface) (b:ℕ):Prop:=
  ∃ L:Row 4,nativeRow L ∈ P ∧ L.totalDegree ≤ b ∧ nativeRow (separant L) ∉ P

/-- Works for curves as well as surfaces, with no assumptions on
projection to the lower jets. The minimum degree is taken only once. -/
theorem cut_or_chart (hp:P.IsPrime) (hf:nativeRow F ∈ P) (hn:F ≠ 0)
    (hd:F.totalDegree ≤ b) (hb:b ≤ 346) :
    UniversalCut P b ∨ SimpleRow P b:=by
  by_contra bad
  let pred (n:ℕ):= ∃ L:Row 4,nativeRow L ∈ P ∧ L ≠ 0 ∧ L.totalDegree = n
  have ex: ∃ n,pred n:= ⟨_,F,hf,hn,rfl⟩
  let d:=Nat.find ex
  have db:d ≤ b:= (Nat.find_min' ex (show pred F.totalDegree from ⟨F,hf,hn,rfl⟩)).trans hd
  obtain ⟨L,hl,hnl,he⟩:=Nat.find_spec ex
  have dpos:0 < d:= (nonconstant hp hl hnl).trans_eq he
  let all (i:Fin 4):= ∀ U:Row 4,nativeRow U ∈ P → U.totalDegree ≤ d → pderiv i U = 0
  have top:all 3:=by
    intro U hu hud
    have h:nativeRow (pderiv 3 U) ∈ P:=by
      by_contra hx
      exact bad (Or.inr ⟨U,hu,hud.trans db,hx⟩)
    by_contra nz
    have hd' :d ≤ (pderiv 3 U).totalDegree:=
      Nat.find_min' ex (show pred (pderiv 3 U).totalDegree from ⟨_,h,nz,rfl⟩)
    have drop:=weightedTotalDegree_pderiv_le_sub (1:Fin 4 → ℕ) 3 U
    rw [weightedTotalDegree_one,weightedTotalDegree_one,Pi.one_apply] at drop
    omega
  have step (i:Fin 3) (a:all i.succ):all i.castSucc:=by
    intro U hu hud
    have small:= (hud.trans db).trans hb
    have h3:=absent small (top U hu hud)
    have hU:= (flow_degree U).trans hud
    have on:nativeRow (partialFlow U) ∈ P:=by
      by_contra hx
      apply bad
      refine Or.inl ⟨nativeRow (partialFlow U),hx,?_,?_⟩
      · rw [native_degree]
        exact hU.trans db
      · intro T hit
        exact Proof05.row_mem.mpr (Proof05.lower_flow_at (R:=U) h3 (Proof05.row_mem.mp (hit hu)))
    exact previous i (absent small (a U hu hud)) (a _ on hU)
  have a2:all 2:=step 2 top
  have a1:all 1:=step 1 a2
  have a0:all 0:=step 0 a1
  have every (i:Fin 4):L.degreeOf i = 0:=by
    apply absent ((he.le.trans db).trans hb)
    fin_cases i
    · exact a0 L hl he.le
    · exact a1 L hl he.le
    · exact a2 L hl he.le
    · exact top L hl he.le
  apply (nonconstant hp hl hnl).not_ge
  apply Finset.sup_le
  intro m hm
  have eq:m = 0:=by
    ext i
    exact Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (every i).le m hm)
  simp [eq]

/-- Even if every iterate vanishes generically, the proper equation
on all solution marks costs at most b in ordinary degree. -/
theorem vertical_cut (p:Proof06.Pair f (pderiv 3 f))
    (hm: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P)
    (hb:f.totalDegree ≤ 346) (hv: ∀ k:ℕ,(pderiv 3)^[k] f ∈ P) :
    UniversalCut P f.totalDegree:=by
  obtain ⟨F,rep⟩:=Proof05.representative p.irred
  have hd:F.totalDegree ≤ f.totalDegree:= (congrArg K1_13.Shape.b rep.shape_eq).le
  rcases cut_or_chart hm.isPrime (rep.mem (hv 0)) rep.irr.ne_zero hd hb with h | ⟨G,hg,_,hs⟩
  · exact h
  have st:Proof06.Stable (Part25.coord 3) P:=by
    by_contra hn
    have prod:Proof06.ProductRule (Part25.coord 3):=by
      intro x y
      change pderiv 3 (x*y) = pderiv 3 x * y + x * pderiv 3 y
      rw [pderiv_mul]
    obtain ⟨k,_,out⟩:=Proof06.nonstable_pair hm.isPrime (p.length_eq hm)
      (Part26.length_guard ((p.bounded hm).trans p.small)) prod hn
    rcases out with h | h
    · exact h (hv k)
    · have h' :=hv (k+1)
      rw [Function.iterate_succ_apply] at h'
      exact h h'
  rw [Proof05.row_sep] at hs
  exact (hs (st _ hg)).elim


end
end Koala6979.Link14
