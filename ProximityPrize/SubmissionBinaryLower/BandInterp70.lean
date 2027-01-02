import ProximityPrize.SubmissionBinaryLower.HybridTests71
import ProximityPrize.SubmissionBinaryLower.BandSystem70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open fl0
lemma m1q{s m M k J r q T o:ℕ}(C:1<=r)
    (f:LP)(B:twOrdGE f k)(z:∃a b,a+b=k/\acO f a b≠0)
    (u:r<s->f.coeff 0≠0 /\ ∀j,ah1 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (v:aod m (M-k) (s-1) r (J-5) q T->K)
    (t:twOrdGE (0-f*biW (bhW v)) M /\
      ∀ _:r<s, ∀i,i<=J->Pl ((0-f*biW (bhW v)).coeff i) (r+2*i) J o):v=0:=by
  let c:=decode (alw q T) (bhW v)
  have d:=uxQ (u3K (A:=Polynomial K) M) t.1
  rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at d
  have D:twOrdGE (akf c) (M-k):=by
    by_cases w:k<=M
    · by_contra n
      have l:=djk B z n
      rw[Nat.add_sub_cancel' w] at l
      exact l d
    · rw[show M-k=0 by omega]
      exact unY _
  apply lXC
  refine liz (J:=J-5) C c (fth v) D ?_
  intro i E
  by_cases h:r<s
  · refine mE7 (u h).1 (u h).2 i ?_
    intro j H
    have b:=t.2 h j (by omega)
    have g:Pl (0:Nu K) (r+2*j) J o:=(awo _ _ _ _).mp (Submodule.zero_mem _)
    have p:=g.sub b
    rw[coeff_sub,coeff_zero,sub_sub_cancel (G:=Nu K)] at p
    exact p.slope
  · have y:auG (akf c) r (J-5) T:=by
      apply ftO
      intro j n
      have w:j.1.1+j.1.2.1<=s-1:=((ujg _ _ _ _ _ _).mp j.2).1
      have x:=u0F (fun e:IL m (s-1)=>q*akE e.1)
        T (bhW v) j n
      exact⟨by omega,(fth v j n).2,(Nat.le_add_right _ _).trans x⟩
    exact(y i).slope
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Nu K):=AddMonoidAlgebra.commRing
open scoped Classical
variable {m n s q T:ℕ}
def emb(h:m<=n)(i:IL m s):IL n s:=
 ⟨i.1,by
  obtain⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
  exact(ujg _ _ _ _ _ _).mpr ⟨hu,lt_of_lt_of_le hv h,hw⟩⟩
def cQO(h:m<=n)(v:FC n s q T->K):FC m s q T->K:=
 fun a=>v ⟨emb h a.1,a.2⟩
lemma trim(h:m<=n)(v:FC n s q T->K):
    twOrdGE (biW v-biW (cQO h v)) m:=by
  let a:=decode (alw q T) v
  let B:Finset (IL n s):=Finset.univ.filter (fun i=>depth i.1<m)
  let f (i:IL n s):LP:=locC (a i)*SI i.1
  have e:biW (cQO h v)=∑i∈B,f i:=by
    change akf (decode (alw q T) (cQO h v))=_
    unfold akf
    apply Finset.sum_bij (fun i _=>emb h i)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((ujg _ _ _ _ _ _).mp i.2).2.1⟩
    · intro i _ j _ k
      exact Subtype.ext (congrArg (fun x:IL n s=>x.val) k)
    · intro i b
      obtain⟨hu,hv,hw⟩:=(ujg _ _ _ _ _ _).mp i.2
      have d:i.1∈uvv m s:=
        (ujg _ _ _ _ _ _).mpr ⟨hu,(Finset.mem_filter.mp b).2,hw⟩
      exact⟨⟨i.1,d⟩,Finset.mem_univ _,rfl⟩
    · intro i _
      rfl
  rw[e]
  let c (i:IL n s):K[X]:=if depth i.1<m then 0 else a i
  have g:biW v - ∑i∈B,f i=akf c:=by
    change (∑i,f i)-∑i∈B,f i=_
    unfold B akf
    rw[Finset.sum_filter,<-Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases b:depth i.1<m<;>simp[c,f,b,locC]
  rw[g]
  exact hN3 c (fun i l=>le_of_not_gt fun o=>l (if_pos o))
lemma m0Y{M k:ℕ}(h:M<=n)(v:FC (n-k) s q T->K)
    (G F:LP)(c:twOrdGE F k)(d:twOrdGE (G-F*biW v) M):
    twOrdGE (G-F*biW (cQO (Nat.sub_le_sub_right h k) v)) M:=by
  have b:=u1J (show M<=k+(M-k) by omega)
    (ulc c (trim (Nat.sub_le_sub_right h k) v))
  have a:=uwI d b
  rw[mul_sub,sub_add_sub_cancel] at a
  exact a
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.udj
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW MX
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
open uia
open scoped Classical
lemma hTU{K:Type} [Field K]{w W s J:ℕ}
  (f:0<w)(c:KerDIdx w W s->K[X])
  (a:totalDegree (∑e,cC (c e)*ucS e.1)<=J):
  ∀e,c e≠0->uck.grade e.1<=J:=by
 intro e d
 by_contra h
 unfold uck.grade at h
 have b:=upw.mp a e.1.1 (2*e.1.2.2.1+e.1.2.1) (by omega)
 apply d
 rw[<-coord_sum f c e]
 simp only[coord,b,coeff_zero]
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
section
open ucK uck ucz DG ujb
open LA ukL Sc Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open LG BE sY
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
