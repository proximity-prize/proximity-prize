import ProximityPrize.SubmissionLower.FrobeniusCore
import ProximityPrize.SubmissionLower.FrobeniusPivot
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Layers.Frob
open MvPolynomial Finset Module
open scoped Classical
local notation "Pol" => MvPolynomial (Fin 4)
variable{E:Type} [Field E]{m p N:ℕ}
def residuePrice(p:ℕ)(e:Fin 4 →₀ ℕ):ℕ:=
 e 2%p+e 3%p+if 10*(e 1%p+2*(e 2%p)+3*(e 3%p))<p then p else 0

def top23(p:ℕ)(F:Pol E)(e:Fin 4 →₀ ℕ):Prop:=
 e∈F.support∧ ∀t∈F.support,t 2%p+t 3%p≤e 2%p+e 3%p

theorem weighted_pivots
  (hm:0< m)(W V:ℕ→ Submodule E (Pol E))
  (S T:Finset (Fin 4 →₀ ℕ))
  (hs:∀j<N, ∀F∈W j,F.support⊆S)
  (ht:∀j≤N, ∀F∈V j,F.support⊆T)
  (hz:∀e∈T,monomial e (1:E)∈V 0)
  (hu:∀j<N, ∀F∈W j, ∀r:Fin 4→Fin m,
   F^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)) (1:E)∈V (j+1))

  (cost:∀{j:ℕ},j≤N→ ∀F∈V j, ∀e,top23 p F e→m*j≤residuePrice p e):
  m*((∑j∈range N,finrank E (W j))*m^4)≤ ∑e∈T,residuePrice p e:=by
 let J:ℕ→Finset (Fin 4 →₀ ℕ):=
  fun j=>T.filter (fun e=> ∃F∈V (j+1),top23 p F e)
 let A:=fun e=>(range N).filter (fun j=>e∈J j)
 have lift (e) (he:e∈T):∃j≤N,(A e).card≤j∧ ∃F∈V j,top23 p F e:=by
  rcases (A e).eq_empty_or_nonempty with h|h
  · refine⟨0,Nat.zero_le _,by simp[h],_,hz e he,?_⟩
    simp[top23]
  let j:=(A e).max' h
  have hj:j∈A e:=max'_mem _ _
  refine⟨j+1,mem_range.mp (mem_filter.mp hj).1,?_,(mem_filter.mp (mem_filter.mp hj).2).2⟩
  have hs':A e⊆range (j+1):=fun i hi=>mem_range.mpr
   (Nat.lt_succ_of_le (le_max' _ _ hi))
  simpa only[card_range] using card_le_card hs'

 have hv: ∑e∈T,m*(A e).card≤ ∑e∈T,residuePrice p e:=by
  refine sum_le_sum fun e he=> ?_
  obtain⟨j,hj,hj',F,hF,hF'⟩:=lift e he
  exact(Nat.mul_le_mul_left m hj').trans (cost hj F hF e hF')
 have hsum: ∑e∈T,(A e).card= ∑j∈range N,(J j).card:=by
  simp only[A,Finset.card_filter]
  rw[sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw[←Finset.card_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
 rw[←Finset.mul_sum,hsum] at hv
 apply le_trans _ hv
 rw[Finset.sum_mul]
 apply Nat.mul_le_mul_left
 refine sum_le_sum fun j hj=> ?_
 have h:=mem_range.mp hj
 refine pivot_transfer hm (W j) S (J j) (hs j h) (V (j+1)) (hu j h) ?_
 intro F hF hne
 obtain⟨e,he,hmax⟩:=exists_max_image F.support (fun e=>e 2%p+e 3%p) (support_nonempty.mpr hne)
 exact⟨e,mem_filter.mpr ⟨ht _ h F hF he,F,hF,he,hmax⟩,MvPolynomial.mem_support_iff.mp he⟩


open Koala73.Geometry Koala73.Loom

theorem weighted_bound{L:Type} [Field L][Algebra E L](x:Fin 4→ L)
  {a w:ℕ}(hm:0< m)
  (cost:∀{j:ℕ}, ∀F∈atOrder E x ((a+4)*m) ((w+6)*m) j,
   ∀e,top23 p F e→j≤residuePrice p e)
  (W:ℕ→ Submodule E (Pol E))
  (hsup:∀j<N,W j≤flat.frame E a w)
  (hgen:∀j<N, ∀F∈W j,
   MvPolynomial.map (algebraMap E L) F∈thick x (j+1)):
  m*((∑j∈range N,finrank E (W j))*m^4) ≤
   ∑e∈gridBox ((a+4)*m) ((w+6)*m),residuePrice p e:=by
 let V:=fun j=>atOrder E x ((a+4)*m) ((w+6)*m) (m*j)
 let S:=gridBox a w
 let T':=gridBox ((a+4)*m) ((w+6)*m)
 have hcap (j) (hj:j<N) (F) (hf:F∈W j):F.support⊆S:=
  gridBox_frame.mp (hsup j hj hf)
 have hv' (j) (_:j≤N) (F) (hf:F∈V j):F.support⊆T':=
  gridBox_frame.mp hf.1
 have hz' (e) (he:e∈T'):monomial e (1:E)∈V 0:=by
  refine⟨gridBox_frame.mpr (support_monomial_subset.trans (singleton_subset_iff.mpr he)),?_⟩
  rw[mul_zero,in_thick]
  intro b hb
  omega

 have hpow (j) (hj:j<N) (F) (hf:F∈W j) (r:Fin 4→Fin m):
   F^m*monomial (Finsupp.equivFunOnFinite.symm (fun i=>(r i).val)) (1:E)
    ∈ V (j+1):=by
  refine⟨gridBox_frame.mpr (gridBox_pack (hsup j hj hf) r),?_⟩
  rw[map_mul,map_pow]
  exact Ideal.mul_mem_right _ _ (high_power_order (hgen j hj _ hf) _)
 exact weighted_pivots hm W V S T' hcap hv' hz' hpow (fun _ F hF e he=>cost F hF e he)

end Aster71.Layers.Frob
end
#print axioms Aster71.Layers.Frob.weighted_bound
