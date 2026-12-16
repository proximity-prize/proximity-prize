import ProximityPrize.SubmissionLower.Proof05Routes
import ProximityPrize.SubmissionLower.Proof06

/-! Ordinary degree version of the vertical cutter. On any prime that
contains a small equation, a short string of flows gives either a proper
section on all marked solutions or a chart in the prime. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Solve15
noncomputable section
open Finset MvPolynomial
open K1_13 (Row Geom shape embed atJet)
open K1_13_6 (partialFlow coefficientDerivative)
open Part25 (nativeRow NativeJets nativeMark)
open Koala6978.Jet4.Subcase2bCore (shape4)
open scoped Classical

local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p

variable {F:Row 4} {P:Ideal NativeJets} {b:ℕ} {f g:NativeJets}

theorem flow_degree (h:F.totalDegree ≤ b): (partialFlow F).totalDegree ≤ b:=by
  have h' : ∀ m ∈ F.support,(F.coeff m).natDegree ≤
      F.support.sup (fun u => (F.coeff u).natDegree):=
    fun _ hm => Finset.le_sup (f:=fun u => (F.coeff u).natDegree) hm
  exact (Koala6978.Jet4.Subcase2bAncAux.partialFlow_xdeg_props h
    (le_refl (K1_13.indexDegree F)) h').1

private theorem scalar_ne {n:ℕ} (hn:0 < n) (h:n ≤ 358): (n:Geom) ≠ 0:=by
  intro e
  exact (not_le_of_gt (h.trans_lt (by decide:358 < K1.p)))
    (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff Geom K1.p n).mp e))

theorem missing_var {i:Fin 4} (h:F.totalDegree ≤ 358) (hz:pderiv i F = 0) :
    F.degreeOf i = 0:=by
  by_contra ne
  have n:=scalar_ne (Nat.pos_of_ne_zero ne) ((F.degreeOf_le_totalDegree i).trans h)
  have n' : (↑(F.degreeOf i):Polynomial Geom) ≠ 0:=by
    rw [← map_natCast (Polynomial.C:Geom →+* Polynomial Geom)]
    exact (map_ne_zero_iff _ Polynomial.C_injective).mpr n
  exact pderiv_ne_zero_of_natCast_ne_zero i F n' hz

private def shiftUnit (i:Fin 3):Row 4:=C (Polynomial.C ((i.val+1:ℕ):Geom))

private theorem commute_flow (i:Fin 3) (h:F.degreeOf i.succ = 0) :
    pderiv i.succ (partialFlow F) = shiftUnit i * pderiv i.castSucc F:=by
  have cf: (coefficientDerivative F).degreeOf i.succ = 0:=by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro m hm
    unfold coefficientDerivative at hm
    obtain ⟨u,hu,hmu⟩:=mem_biUnion.mp (MvPolynomial.support_sum hm)
    have e:m = u:=mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
    exact degreeOf_le_iff.mp h.le m (e.symm ▸ hu)
  have z (k:Fin 3):pderiv i.succ (pderiv k.castSucc F) = 0:=
    pderiv_eq_zero_of_degreeOf_eq_zero
      (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans h.le))
  rw [partialFlow,map_add,pderiv_eq_zero_of_degreeOf_eq_zero cf,zero_add,
    map_sum,Finset.sum_eq_single i]
  · simp only [shiftUnit,pderiv_mul,z,mul_zero,add_zero,pderiv_C,zero_mul,zero_add,
      pderiv_X_self,mul_one]
  · intro k _ hk
    have hn:k.succ ≠ i.succ:=fun e => hk (Fin.succ_inj.mp e)
    rw [pderiv_mul,z,mul_zero,add_zero,pderiv_mul,pderiv_C,zero_mul,zero_add,
      pderiv_X_of_ne hn,mul_zero,zero_mul]
  · simp

theorem flow_pull (i:Fin 3) (h:F.degreeOf i.succ = 0)
    (hm:nativeRow (pderiv i.succ (partialFlow F)) ∈ P) :
    nativeRow (pderiv i.castSucc F) ∈ P:=by
  have hu:IsUnit (shiftUnit i):=
    ((isUnit_iff_ne_zero.mpr (scalar_ne (Nat.succ_pos i.val)
      (by have:=i.isLt; omega))).map Polynomial.C).map C
  rw [commute_flow i h,map_mul] at hm
  exact (P.unit_mul_mem_iff_mem (hu.map nativeRow)).mp hm

theorem flow_zero (i:Fin 3) (h:F.totalDegree ≤ 358)
    (hn:F.degreeOf i.succ = 0) (hz:F.degreeOf i.castSucc = 0) :
    (partialFlow F).degreeOf i.succ = 0:=by
  apply missing_var (flow_degree h)
  rw [commute_flow i hn,pderiv_eq_zero_of_degreeOf_eq_zero hz,mul_zero]

def allMarks (P:Ideal NativeJets) (x:NativeJets):Prop:=
  ∀ S:Polynomial Geom,P ≤ nativeMark S → x ∈ nativeMark S

theorem chart_or_section (hp:P.IsPrime) (hf:nativeRow F ∈ P) (hn:F ≠ 0)
    (hd:F.totalDegree ≤ b) (cap:b ≤ 358) :
    (∃ x:NativeJets,(shape4 x).b ≤ b ∧ x ∉ P ∧ allMarks P x) ∨
    ∃ x:NativeJets,(shape4 x).b ≤ b ∧ x ∈ P ∧ pderiv 3 x ∉ P:=by
  let E (n:ℕ):= ∃ L:Row 4,nativeRow L ∈ P ∧ L ≠ 0 ∧ L.totalDegree = n
  have ex: ∃ n,E n:= ⟨_,F,hf,hn,rfl⟩
  obtain ⟨L,hl,hne,eq⟩:=Nat.find_spec ex
  have dl:=eq.le.trans ((Nat.find_min' ex (show E F.totalDegree from
    ⟨F,hf,hn,rfl⟩)).trans hd)
  have nonzero:L.totalDegree ≠ 0:=by
    intro hz
    have e: (nativeRow L).totalDegree = 0:=by
      change (shape4 (nativeRow L)).b = 0
      rw [Proof05.row_shape]
      exact hz
    have ec:=totalDegree_eq_zero_iff_eq_C.mp e
    have hc: (nativeRow L).coeff 0 ≠ 0:=
      fun h => Proof05.row_nonzero hne (ec.trans (by rw [h,map_zero]))
    have unit:IsUnit (nativeRow L):=by
      rw [ec]
      exact (isUnit_iff_ne_zero.mpr hc).map C
    exact hp.ne_top (P.eq_top_of_isUnit_mem hl unit)
  have least (i:Fin 4) (hm:nativeRow (pderiv i L) ∈ P):L.degreeOf i = 0:=by
    apply missing_var (dl.trans cap)
    by_contra bad
    have l:=Nat.find_min' ex (show E (pderiv i L).totalDegree from ⟨_,hm,bad,rfl⟩)
    have u:=weightedTotalDegree_pderiv_le_sub (1:Fin 4 → ℕ) i L
    rw [weightedTotalDegree_one,weightedTotalDegree_one,Pi.one_apply] at u
    omega
  by_contra bad
  have close (U:Row 4) (hu:nativeRow U ∈ P) (du:U.totalDegree ≤ b) :
      nativeRow (pderiv 3 U) ∈ P:=by
    rw [show nativeRow (pderiv 3 U) = pderiv 3 (nativeRow U) from Proof05.row_sep U]
    exact Classical.byContradiction fun h => bad (Or.inr
      ⟨nativeRow U,by rw [Proof05.row_shape]; exact du,hu,h⟩)
  have step (U:Row 4) (hu:nativeRow U ∈ P) (du:U.totalDegree ≤ b)
      (absent:U.degreeOf 3 = 0):nativeRow (partialFlow U) ∈ P:=by
    by_contra out
    apply bad
    left
    refine ⟨nativeRow (partialFlow U),by rw [Proof05.row_shape]; exact flow_degree du,out,?_⟩
    exact fun S h => Proof05.row_mem.mpr (Proof05.lower_flow_at absent (Proof05.row_mem.mp (h hu)))
  have e₃:=least 3 (close L hl dl)
  have h₁:=step L hl dl e₃
  have d₁:=flow_degree dl
  have e₂:=least 2 (flow_pull (F:=L) 2 e₃ (close _ h₁ d₁))
  have z₃:=flow_zero (F:=L) 2 (dl.trans cap) e₃ e₂
  have h₂:=step _ h₁ d₁ z₃
  have d₂:=flow_degree d₁
  have e₁:=least 1 (flow_pull (F:=L) 1 e₂
    (flow_pull (F:=partialFlow L) 2 z₃ (close _ h₂ d₂)))
  have z₂:=flow_zero (F:=L) 1 (dl.trans cap) e₂ e₁
  have zz:=flow_zero (F:=partialFlow L) 2 (d₁.trans cap) z₃ z₂
  have h₃:=step _ h₂ d₂ zz
  have e₀:=least 0 (flow_pull (F:=L) 0 e₁ (flow_pull (F:=partialFlow L) 1 z₂
    (flow_pull (F:=partialFlow (partialFlow L)) 2 zz (close _ h₃ (flow_degree d₂)))))
  have zero (i:Fin 4):L.degreeOf i = 0:=by
    fin_cases i
    · exact e₀
    · exact e₁
    · exact e₂
    · exact e₃
  apply nonzero
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  have e:m = 0:=by
    ext i
    exact Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (zero i).le m hm)
  simp [e]

theorem closed_pair (pair:Proof06.Pair f g) (h: (Ideal.span {f,g}).IsMinimalPrime P)
    (hf: ∀ n:ℕ,(pderiv 3)^[n] f ∈ P) (hg: ∀ n:ℕ,(pderiv 3)^[n] g ∈ P) :
    Proof06.Stable (Part25.coord 3) P:=by
  by_contra bad
  have rule:Proof06.ProductRule (Part25.coord 3):=by
    intro x y
    change pderiv 3 (x*y) = pderiv 3 x * y + x * pderiv 3 y
    rw [pderiv_mul]
  obtain ⟨n,_,hn⟩:=Proof06.nonstable_pair h.isPrime (pair.length_eq h)
    (Part26.length_guard ((pair.bounded h).trans pair.small)) rule bad
  exact hn.elim (fun u => u (hf n)) (fun u => u (hg n))

end
end Koala6979.Solve15
