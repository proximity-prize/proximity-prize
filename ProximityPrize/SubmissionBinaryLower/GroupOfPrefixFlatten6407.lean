import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixForestResultant6407
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 4000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def CRC (s:K[X]):K[X]:=s/ₘ X
theorem GAd (s:K[X]):s=C (s.eval 0)+X*CRC s:=by
 simpa [CRC,modByMonic_X] using (modByMonic_add_div s X).symm
noncomputable def AJ1.APv:{h:ℕ}->AJ1 K[X] h->K[X]->ℕ
 | 0,t,s=>if t.1.eval 0=s.eval 0 then t.2 else 0
 | _+1,t,s=>if t.1.eval 0=s.eval 0 then
   t.2.1+(t.2.2.map (fun child=>child.APv (CRC s))).sum else 0
private theorem K5 (p:Nd K) (y:K):
  Afb (VZ 0 y p)=p.comp (C (C y)+C (X:K[X])*X):=by
 have z:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
  apply RingHom.ext
  intro q
  change q.comp (C (0:K)+X)=q
  simp
 change (VZ 0 y p).comp (C (X:K[X])*X)=_
 unfold VZ
 rw[z,Polynomial.map_id,comp_assoc,add_comp,C_comp,X_comp]
private abbrev K2:K[X]→+*K:=evalRingHom 0
structure GSn (B:ℕ) (p q:Nd K) (Kw:ℕ) where
 trees:List (AJ1 K[X] B)
 admissible:∀ t∈trees,t.admissible K2
 distinct:trees.Pairwise (fun t u=>K2 t.center≠K2 u.center)
 mass:(trees.map AJ1.mass).sum<=Kw
 left:∀ t∈trees,t.satisfies X p
 right:∀ t∈trees,t.satisfies X q
 HeQ:∀ s:K[X],p.eval s≠0->ulg p q s<=B ->
  (trees.map (fun t=>t.APv s)).sum=ulg p q s
structure LEP (B:ℕ) (p q:Nd K) (Kw:ℕ) where
 core:GSn B p q Kw
 roots:∀ y:K,0<B->(residue p).eval y=0->(residue q).eval y=0 ->
  ∃ t∈core.trees,t.center=C y
 Odp:∀ t∈core.trees,∃ y:K,t.center=C y/\
  AE8 (VZ 0 y p) t.mass/\AE8 (VZ 0 y q) t.mass/\
  (¬AE8 (VZ 0 y p) (t.mass+1)\/¬AE8 (VZ 0 y q) (t.mass+1))
private theorem K8 {A:Type*} (T:Finset A) (f:A->ℕ):
  (T.toList.map f).sum=∑ a∈T,f a:=
 Multiset.sum_map_toList _ _
noncomputable def Jmy (B:ℕ) (p q:Nd K) (Kw:ℕ)
  (pn:p≠0) (qn:q≠0)
  (ADn:(residue p≠0/\(residue p).natDegree<=Kw) \/
   (residue q≠0/\(residue q).natDegree<=Kw)):
  LEP B p q Kw:=by
 classical
 induction B generalizing p q Kw with
 | zero=>
  exact ⟨⟨[],by simp,by simp,by simp,by simp,by simp,
   fun _ _ h=>(Nat.eq_zero_of_le_zero h).symm⟩,
   fun _ pos=>False.elim (by omega),by simp⟩
 | succ B ih=>
  let f:=if residue p=0 then residue q else residue p
  have fn:f≠0:=by
   unfold f
   split_ifs with z
   .exact (ADn.resolve_left (by simp[z])).1
   .exact z
  let S:=f.roots.toFinset.filter (fun y=>(residue p).eval y=0/\(residue q).eval y=0)
  have root (y:K):y∈S↔(residue p).eval y=0/\(residue q).eval y=0:=by
   constructor
   .exact fun h=>(Finset.mem_filter.mp h).2
   .intro h
    apply Finset.mem_filter.mpr
    refine ⟨Multiset.mem_toFinset.mpr ((mem_roots fn).mpr ?_),h⟩
    unfold IsRoot f
    split_ifs<;>tauto
  have ex (y:S):=STn p q pn qn y.val
   ((root y.val).mp y.property).1 ((root y.val).mp y.property).2
  choose m v w props using ex
  have normalized (y:S):
    (residue (v y)≠0/\(residue (v y)).natDegree<=m y) \/
     (residue (w y)≠0/\(residue (w y)).natDegree<=m y):=by
   rcases props y with ⟨_,op,oq,ex,ep,eq,_⟩
   exact ex.elim (fun t=>Or.inl
    ⟨uxE _ _ _ op t ep,uzK _ _ _ ep⟩)
    (fun t=>Or.inr ⟨uxE _ _ _ oq t eq,uzK _ _ _ eq⟩)
  let E (y:S):=(ih (v y) (w y) (m y) (props y).2.2.2.2.2.2.1
   (props y).2.2.2.2.2.2.2.1 (normalized y)).core
  let T (y:S):AJ1 K[X] (B+1):=(C y.val,m y,(E y).trees)
  let L:=S.attach.toList.map T
  have site (t:AJ1 K[X] (B+1)) (mem:t∈L):∃ y:S,T y=t:=by
   obtain ⟨y,_,e⟩:=List.mem_map.mp mem
   exact ⟨y,e⟩
  refine ⟨⟨L,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  .intro t ht
   obtain ⟨y,rfl⟩:=site t ht
   exact ⟨(props y).1,(E y).mass,(E y).distinct,(E y).admissible⟩
  .rw[List.pairwise_map]
   apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList _)
   intro a b _ _ ne
   change (C a.val:K[X]).eval 0≠(C b.val:K[X]).eval 0
   simpa using fun e:a.val=b.val=>ne (Subtype.ext e)
  .let M (y:K):=if hy:y∈S then m ⟨y,hy⟩ else 0
   have t:(L.map AJ1.mass).sum=∑ y∈S,M y:=by
    simp only[L,List.map_map,K8]
    rw[<-Finset.sum_attach S M]
    apply Finset.sum_congr rfl
    intro y _
    change m y=M y.val
    exact (show M y.val=m ⟨y.val,y.property⟩ from dif_pos y.property).symm
   rw[t]
   rcases ADn with ⟨pn₀,dc⟩ | ⟨qn₀,dc⟩
   .exact (M54 p pn₀ S M (fun y hy=>by
     rw[show M y=m ⟨y,hy⟩ from dif_pos hy];exact (props ⟨y,hy⟩).2.1)).trans dc
   .exact (M54 q qn₀ S M (fun y hy=>by
     rw[show M y=m ⟨y,hy⟩ from dif_pos hy];exact (props ⟨y,hy⟩).2.2.1)).trans dc
  .intro t ht
   obtain ⟨y,rfl⟩:=site t ht
   refine ⟨v y,?_,(E y).left⟩
   have z:=(props y).2.2.2.2.1
   rw[K5,<-C_pow] at z
   exact z
  .intro t ht
   obtain ⟨y,rfl⟩:=site t ht
   refine ⟨w y,?_,(E y).right⟩
   have z:=(props y).2.2.2.2.2.1
   rw[K5,<-C_pow] at z
   exact z
  .intro s sn sc
   have A0e:(L.map (fun t=>t.APv s)).sum=∑ y∈S.attach,(T y).APv s:=by
    simp[L,List.map_map,K8,Function.comp_def]
   rw[A0e]
   by_cases sr:s.eval 0∈S
   .let y:S:=⟨s.eval 0,sr⟩
    have good:=(props y).2.2.2.2.2.2.2.2 s (CRC s) (GAd s) sn
    rw[Finset.sum_eq_single y]
    .change (if (C y.val:K[X]).eval 0=s.eval 0 then _ else 0)=_
     rw[if_pos (by simp[y])]
     have pos:=(props y).1
     rw[(E y).HeQ _ good.1 (by omega)]
     exact good.2.symm
    .intro z _ ne
     change (if (C z.val:K[X]).eval 0=s.eval 0 then _ else 0)=0
     rw[if_neg (fun eq=>ne (Subtype.ext (by simpa [y] using eq)))]
    .simp
   .rw[Finset.sum_eq_zero]
    .apply Eq.symm
     apply Nat.eq_zero_of_not_pos
     intro positive
     exact sr ((root _).mpr ((Rps p q s sn).mp positive))
    .intro y _
     change (if (C y.val:K[X]).eval 0=s.eval 0 then _ else 0)=0
     rw[if_neg (by
      intro eq
      have e:y.val=s.eval 0:=by simpa using eq
      exact sr (e ▸ y.property))]
  .intro y _ hp hq
   have ys:y∈S:=(root y).mpr ⟨hp,hq⟩
   refine ⟨T ⟨y,ys⟩,?_,rfl⟩
   exact List.mem_map.mpr ⟨⟨y,ys⟩,by simp,rfl⟩
  .intro t ht
   obtain ⟨y,rfl⟩:=site t ht
   exact ⟨y.val,rfl,(props y).2.1,(props y).2.2.1,(props y).2.2.2.1⟩
end ProximityPrize.SubmissionBinaryLower.ucD
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
section
open Polynomial
open scoped Classical BigOperators
section
variable {R S k:Type*} [CommRing R] [IsDomain R]
 [CommRing S] [IsDomain S] [Field k]
def AJ1.map (φ:R→+*S):{h:ℕ}->AJ1 R h->AJ1 S h
 | 0,t=>(φ t.1,t.2)
 | _+1,t=>(φ t.1,t.2.1,t.2.2.map (AJ1.map φ))
@[simp] theorem AJ1.map_center (φ:R→+*S) {h:ℕ} (t:AJ1 R h):
  (t.map φ).center=φ t.center:=by cases h<;>rfl
@[simp] theorem AJ1.map_mass (φ:R→+*S) {h:ℕ} (t:AJ1 R h):
  (t.map φ).mass=t.mass:=by cases h<;>rfl
@[simp] theorem AJ1.map_squareMass (φ:R→+*S) {h:ℕ} (t:AJ1 R h):
  (t.map φ).squareMass=t.squareMass:=by
 induction h with
 | zero=>rfl
 | succ h ih=>
  change t.2.1^2+((t.2.2.map (AJ1.map φ)).map AJ1.squareMass).sum=_
  rw[List.map_map]
  have e:(AJ1.squareMass ∘ AJ1.map φ:AJ1 R h->ℕ)=AJ1.squareMass:=by
   funext c
   exact ih c
  rw[e]
  rfl
theorem AJ1.map_admissible (φ:R→+*S) (r:S→+*k) {h:ℕ} (t:AJ1 R h)
  (good:t.admissible (r.comp φ)):(t.map φ).admissible r:=by
 induction h with
 | zero=>exact good
 | succ h ih=>
  change 0<t.2.1/\((t.2.2.map (AJ1.map φ)).map AJ1.mass).sum<=t.2.1/\
   (t.2.2.map (AJ1.map φ)).Pairwise (fun a b=>r a.center≠r b.center)/\
   ∀ c∈t.2.2.map (AJ1.map φ),c.admissible r
  refine ⟨good.1,?_,?_,?_⟩
  .rw[List.map_map]
   have e:(AJ1.mass ∘ AJ1.map φ:AJ1 R h->ℕ)=AJ1.mass:=by
    funext c
    exact AJ1.map_mass φ c
   rw[e]
   exact good.2.1
  .rw[List.pairwise_map]
   simpa only [AJ1.map_center,RingHom.comp_apply] using good.2.2.1
  .intro c hc
   obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
   exact ih d (good.2.2.2 _ hd)
theorem AJ1.map_satisfies (φ:R→+*S) (π:R) {h:ℕ} (t:AJ1 R h)
  (p:R[X]) (hp:t.satisfies π p):(t.map φ).satisfies (φ π) (p.map φ):=by
 induction h generalizing p with
 | zero=>
  change B83 (φ π) (φ t.1) 1 t.2 (p.map φ)
  change B83 π t.1 1 t.2 p at hp
  unfold B83 at*
  obtain ⟨q,e⟩:=hp
  refine ⟨q.map φ,?_⟩
  have v:=congrArg (Polynomial.map φ) e
  rw[map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_pow,map_pow] at v
  simpa only [map_pow,pow_one] using v
 | succ h ih=>
  obtain ⟨q,e,all⟩:=hp
  refine ⟨q.map φ,?_,?_⟩
  .have v:=congrArg (Polynomial.map φ) e
   rw[map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_pow] at v
   exact v
  .intro c hc
   obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
   exact ih d q (all d hd)
end
section
variable {R k:Type*} [CommRing R] [IsDomain R] [Field k]
local notation (priority := high) "X" => Polynomial.X
theorem M18 (f g:R[X]) (d e:ℕ) (fn:f≠0)
  (fd:f.natDegree<=d) (gd:g.natDegree<=e) (c:R) (l:ℕ):
  resultant (f*(X-C c)^l) g (d+l) e=
   resultant f g d e*(g.eval c)^l:=by
 let p:R[X]:=(X-C c)^l
 have GpR:p.natDegree=l:=by simp[p,natDegree_pow]
 have fm:(f*p).natDegree=f.natDegree+l:=by
  rw[natDegree_mul fn (pow_ne_zero _ (X_sub_C_ne_zero _)),GpR]
 let k:=d-f.natDegree
 have APg:f.natDegree+k=d:=Nat.add_sub_of_le fd
 change resultant (f*p) g (d+l) e=_
 calc
  _=resultant (f*p) g ((f.natDegree+l)+k) e:=by congr 1;omega
  _=(-1)^(e*k)*(g.coeff e)^k*resultant (f*p) g (f.natDegree+l) e:=
   resultant_add_left_deg _ _ _ _ _ fm.le
  _=(-1)^(e*k)*(g.coeff e)^k*(resultant f g f.natDegree e*(g.eval c)^l):=by
   rw[<-GpR,resultant_mul_left _ _ _ _ gd,GpR]
   exact congrArg (fun a:R=>(-1)^(e*k)*(g.coeff e)^k*(resultant f g f.natDegree e*a))
    (resultant_X_sub_C_pow_left c g l e gd)
  _=_:=by
   rw[<-APg,resultant_add_left_deg _ _ _ _ _ le_rfl]
   ring
theorem SEa (π:R) (pn:π≠0)
  (red:R→+*k) (EJe:red π=0) (units:∀ x,red x≠0->IsUnit x)
  {h n:ℕ} (F:Fin n->AJ1 R h)
  (ad:∀ i,(F i).admissible red)
  (separated:Pairwise fun i j=>red (F i).center≠red (F j).center)
  (f g:R[X]) (d e:ℕ) (dp:0<d) (ep:0<e)
  (fd:f.natDegree<=d) (gd:g.natDegree<=e)
  (fne:f≠0) (c:R) (reg:IsUnit (g.eval c))
  (IlB:(∑ i,(F i).mass)<=e)
  (hf:∀ i,(F i).satisfies π f) (hg:∀ i,(F i).satisfies π g):
  π^(∑ i,(F i).squareMass)∣resultant f g d e:=by
 let p:R[X]:=(X-C c)^e
 have pd:p.natDegree=e:=by simp[p,natDegree_pow]
 have le:(f*p).natDegree<=d+e:=natDegree_mul_le.trans (by rw[pd];omega)
 have H:=SEZ π pn red EJe units F ad separated
  (f*p) g (d+e) e (by omega) ep le gd (by omega) IlB
  (fun i=>AJ1.mul_right π _ _ p (hf i)) hg
 change _∣resultant (f*(X-C c)^e) g (d+e) e at H
 rw[M18 f g d e fne fd gd c e] at H
 exact (IsUnit.dvd_mul_right (reg.pow e)).mp H
end
end
section
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
section
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
private abbrev red:PowerSeries K→+*K:=PowerSeries.constantCoeff
private abbrev φ:K[X]→+*PowerSeries K:=coeToPowerSeries.ringHom
private theorem K3:(red:PowerSeries K→+*K).comp φ=evalRingHom 0:=by
 apply RingHom.ext
 intro a
 simp only[RingHom.comp_apply,coeToPowerSeries.ringHom_apply,Polynomial.constantCoeff_coe,
  coe_evalRingHom,coeff_zero_eq_eval_zero]
private theorem K4 (a:PowerSeries K) (h:red a≠0):IsUnit a:=
 PowerSeries.isUnit_iff_constantCoeff.mpr h.isUnit
theorem ICE {B:ℕ} {p q:Nd K} {d e:ℕ}
  (trees:List (AJ1 K[X] B))
  (adm:∀ t∈trees,t.admissible (evalRingHom 0:K[X]→+*K))
  (dist:trees.Pairwise (fun t u=>t.center.eval 0≠u.center.eval 0))
  (mass:(trees.map AJ1.mass).sum<=e)
  (left:∀ t∈trees,t.satisfies (X:K[X]) p)
  (right:∀ t∈trees,t.satisfies (X:K[X]) q)
  (dp:0<d) (ep:0<e)
  (pd:p.natDegree<=d) (qd:q.natDegree<=e) (pn:p≠0)
  (c:K) (reg:(residue q).eval c≠0):
  (X:K[X])^((trees.map AJ1.squareMass).sum)∣resultant p q d e:=by
 classical
 let F (i:Fin trees.length):=(trees.get i).map (φ:K[X]→+*PowerSeries K)
 have mem (i:Fin trees.length):trees.get i∈trees:=List.get_mem _ _
 have ad (i:Fin trees.length):(F i).admissible red:=
  AJ1.map_admissible (φ:K[X]→+*PowerSeries K) (red:PowerSeries K→+*K)
   (trees.get i) (by rw[K3];exact adm _ (mem i))
 have sep:Pairwise fun i j=>red (F i).center≠red (F j).center:=by
  intro i j ne
  have h (i:Fin trees.length):red (F i).center=(trees.get i).center.eval 0:=by
   rw[AJ1.map_center,<-RingHom.comp_apply,K3]
   rfl
  rw[h,h]
  rcases lt_or_gt_of_ne ne with l | l
  .exact List.pairwise_iff_get.mp dist _ _ l
  .exact Ne.symm (List.pairwise_iff_get.mp dist _ _ l)
 have ms:(∑ i,(F i).mass)=(trees.map AJ1.mass).sum:=by
  simp only[F,AJ1.map_mass]
  rw[<-List.sum_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map trees AJ1.mass)
 have sq:(∑ i,(F i).squareMass)=(trees.map AJ1.squareMass).sum:=by
  simp only[F,AJ1.map_squareMass]
  rw[<-List.sum_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map trees AJ1.squareMass)
 have hπ:φ (X:K[X])=PowerSeries.X:=Polynomial.coe_X
 have pF (i:Fin trees.length):(F i).satisfies PowerSeries.X (p.map φ):=by
  rw[<-hπ]
  exact AJ1.map_satisfies φ _ _ _ (left _ (mem i))
 have qF (i:Fin trees.length):(F i).satisfies PowerSeries.X (q.map φ):=by
  rw[<-hπ]
  exact AJ1.map_satisfies φ _ _ _ (right _ (mem i))
 have n:p.map φ≠0:=fun z=>pn ((Polynomial.map_injective φ (Polynomial.coe_injective K))
   (by simpa only [Polynomial.map_zero] using z))
 have eQ:red ((q.map (φ:K[X]→+*PowerSeries K)).eval (PowerSeries.C c))=
   (residue q).eval c:=by
  rw[<-eval₂_at_apply (p:=q.map (φ:K[X]→+*PowerSeries K)) red,eval₂_map,K3,<-eval_map]
  simp
 have H:=SEa PowerSeries.X PowerSeries.X_ne_zero red
  (by simp) K4 F ad sep _ _ d e dp ep (natDegree_map_le.trans pd)
  (natDegree_map_le.trans qd) n (PowerSeries.C c) (K4 _ (eQ ▸ reg))
  (by rw[ms];exact mass) pF qF
 rw[resultant_map_map,sq] at H
 rw[Polynomial.X_pow_dvd_iff]
 intro j hj
 simpa only [coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe] using
  (PowerSeries.X_pow_dvd_iff.mp H) j hj
theorem GSn.resultant_budget_left {B:ℕ} {p q:Nd K} {d e:ℕ}
  (E:GSn B p q e) (dp:0<d) (ep:0<e)
  (pd:p.natDegree<=d) (qd:q.natDegree<=e) (pn:p≠0)
  (c:K) (reg:(residue q).eval c≠0):
  (X:K[X])^((E.trees.map AJ1.squareMass).sum)∣resultant p q d e:=
 ICE E.trees E.admissible E.distinct E.mass E.left E.right
  dp ep pd qd pn c reg
theorem GSn.resultant_budget_right {B:ℕ} {p q:Nd K} {d e:ℕ}
  (E:GSn B p q d) (dp:0<d) (ep:0<e)
  (pd:p.natDegree<=d) (qd:q.natDegree<=e) (qn:q≠0)
  (c:K) (reg:(residue p).eval c≠0):
  (X:K[X])^((E.trees.map AJ1.squareMass).sum)∣resultant p q d e:=by
 have H:=ICE E.trees E.admissible E.distinct E.mass E.right E.left
  ep dp qd pd qn c reg
 rw[resultant_comm q p e d] at H
 exact (IsUnit.dvd_mul_left (isUnit_one.neg.pow _)).mp H
theorem Mx7 [Infinite K] (B:ℕ) (p q:Nd K) (d e:ℕ)
  (dp:0<d) (ep:0<e) (pd:p.natDegree<=d) (qd:q.natDegree<=e)
  (pn:p≠0) (qn:q≠0) (prim:residue p≠0\/residue q≠0):
  ∃ Kw,Kw<=max d e/\∃ E:LEP B p q Kw,
   (X:K[X])^((E.core.trees.map AJ1.squareMass).sum)∣resultant p q d e:=by
 have site (s:K[X]) (ne:s≠0):∃ c,s.eval c≠0:=by
  by_contra! all
  exact ne (zero_of_eval_zero _ all)
 rcases prim with h | h
 .let E:=Jmy B p q d pn qn (Or.inl ⟨h,natDegree_map_le.trans pd⟩)
  obtain ⟨c,reg⟩:=site (residue p) h
  exact ⟨d,le_max_left _ _,E,E.core.resultant_budget_right dp ep pd qd qn c reg⟩
 .let E:=Jmy B p q e pn qn (Or.inr ⟨h,natDegree_map_le.trans qd⟩)
  obtain ⟨c,reg⟩:=site (residue q) h
  exact ⟨e,le_max_right _ _,E,E.core.resultant_budget_left dp ep pd qd pn c reg⟩
end
section
variable {K:Type*} [Field K] [CharP K 2]
abbrev Event (K:Type*):=List K × ℕ
noncomputable def AJ1.entries:{h:ℕ}->AJ1 K[X] h->List (Event K)
 | 0,t=>[([t.1.eval 0],t.2)]
 | _+1,t=>
  ([t.1.eval 0],t.2.1)::
   t.2.2.flatMap (fun child=>child.entries.map (fun e=>(t.1.eval 0::e.1,e.2)))
def Arq (c:List K) (s:K[X]):Prop:=
 ∀ i:Fin c.length,s.coeff i.val=c.get i
theorem u2w (s:K[X]) (i:ℕ):
  (CRC s).coeff i=s.coeff (i+1):=by
 conv_rhs=>rw[GAd s]
 simp[coeff_add,coeff_X_mul]
theorem us6 (y:K) (c:List K) (s:K[X]):
  Arq (y::c) s↔y=s.eval 0/\Arq c (CRC s):=by
 constructor
 .intro h
  refine ⟨?_,?_⟩
  .simpa [Arq,coeff_zero_eq_eval_zero] using (h 0).symm
  .intro i
   rw[u2w]
   exact h i.succ
 .rintro ⟨hy,h⟩ i
  induction i using Fin.cases with
  | zero=>simpa [coeff_zero_eq_eval_zero] using hy.symm
  | succ i=>simpa [u2w] using h i
private theorem G2y {A B:Type*} (f:A->List B) (g:B->ℕ) (L:List A):
  ((L.flatMap f).map g).sum=(L.map (fun a=>((f a).map g).sum)).sum:=by
 induction L with
 | nil=>rfl
 | cons x xs ih=>simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
theorem AJ1.entries_squareMass {h:ℕ} (t:AJ1 K[X] h):
  (t.entries.map (fun e=>e.2^2)).sum=t.squareMass:=by
 induction h with
 | zero=>simp[AJ1.entries,AJ1.squareMass]
 | succ h ih=>
  simp only[AJ1.entries,AJ1.squareMass,List.map_cons,List.sum_cons,G2y]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rw[List.map_map]
  exact ih c
theorem AJ1.entries_reward {h:ℕ} (t:AJ1 K[X] h) (s:K[X]):
  (t.entries.map (fun e=>if Arq e.1 s then e.2 else 0)).sum=t.APv s:=by
 classical
 induction h generalizing s with
 | zero=>simp[AJ1.entries,AJ1.APv,Arq,coeff_zero_eq_eval_zero,eq_comm]
 | succ h ih=>
  simp only[AJ1.entries,AJ1.APv,List.map_cons,List.sum_cons,G2y]
  have em:Arq [t.1.eval 0] s↔t.1.eval 0=s.eval 0:=by
   simp[Arq,coeff_zero_eq_eval_zero,eq_comm]
  rw[em]
  let g (e:Event K):=if Arq (t.1.eval 0::e.1) s then e.2 else 0
  have gc (c:AJ1 K[X] h):
    (List.map (fun e=>if Arq e.1 s then e.2 else 0)
     (List.map (fun e=>(t.1.eval 0::e.1,e.2)) c.entries)).sum=(c.entries.map g).sum:=by
   rw[List.map_map]
   rfl
  simp only[gc]
  by_cases e:t.1.eval 0=s.eval 0
  .rw[if_pos e,if_pos e]
   congr 1
   apply congrArg List.sum
   apply List.map_congr_left
   intro c _
   have ge:g=fun v=>if Arq v.1 (CRC s) then v.2 else 0:=by
    funext v
    simp[g,us6,e]
   rw[ge]
   exact ih c (CRC s)
  .rw[if_neg e,if_neg e,zero_add]
   have ge:g=fun _=>0:=by
    funext v
    simp[g,us6,e]
   simp[ge]
theorem AJ1.entries_nonempty_key {h:ℕ} (t:AJ1 K[X] h):
  ∀ e∈t.entries,e.1≠[]:=by
 cases h
 .simp[AJ1.entries]
 .intro e he
  change e∈_::_ at he
  rcases List.mem_cons.mp he with rfl | he
  .simp
  .obtain ⟨c,_,hc⟩:=List.mem_flatMap.mp he
   obtain ⟨v,_,rfl⟩:=List.mem_map.mp hc
   simp
theorem AJ1.entries_head {h:ℕ} (t:AJ1 K[X] h) (e:Event K)
  (he:e∈t.entries):∃ ADd,e.1=t.center.eval 0::ADd:=by
 cases h with
 | zero=>
  change e∈[([t.1.eval 0],t.2)] at he
  obtain rfl:=List.mem_singleton.mp he
  exact ⟨[],rfl⟩
 | succ h=>
  change e∈_::_ at he
  rcases List.mem_cons.mp he with rfl | he
  .exact ⟨[],rfl⟩
  .obtain ⟨c,_,hc⟩:=List.mem_flatMap.mp he
   obtain ⟨v,_,rfl⟩:=List.mem_map.mp hc
   exact ⟨v.1,rfl⟩
theorem AJ1.entries_pos {h:ℕ} (t:AJ1 K[X] h)
  (good:t.admissible (evalRingHom 0:K[X]→+*K)):
  ∀ e∈t.entries,0<e.2:=by
 induction h with
 | zero=>
  intro e he
  change e∈[([t.1.eval 0],t.2)] at he
  obtain rfl:=List.mem_singleton.mp he
  exact good
 | succ h ih=>
  intro e he
  change e∈_::_ at he
  rcases List.mem_cons.mp he with rfl | he
  .exact good.1
  .obtain ⟨c,ct,hc⟩:=List.mem_flatMap.mp he
   obtain ⟨v,vc,rfl⟩:=List.mem_map.mp hc
   exact ih c (good.2.2.2 _ ct) v vc
private theorem K7 {A B:Type*} (rel:B->B->Prop)
  (L:List A) (f:A->List B) (inner:∀ a∈L,(f a).Pairwise rel)
  (AFX:L.Pairwise (fun a b=>∀ x∈f a,∀ y∈f b,rel x y)):
  (L.flatMap f).Pairwise rel:=by
 induction L with
 | nil=>simp
 | cons a L ih=>
  rw[List.flatMap_cons,List.pairwise_append]
  refine ⟨inner _ (by simp),ih (fun c hc=>inner c (by simp[hc])) (List.pairwise_cons.mp AFX).2,?_⟩
  intro x hx y hy
  obtain ⟨c,cl,cy⟩:=List.mem_flatMap.mp hy
  exact (List.pairwise_cons.mp AFX).1 c cl x hx y cy
private theorem K6 {h:ℕ} (t u:AJ1 K[X] h)
  (d:t.center.eval 0≠u.center.eval 0) (e:Event K) (ee:e∈t.entries)
  (f:Event K) (ff:f∈u.entries):e.1≠f.1:=by
 obtain ⟨L,eL⟩:=t.entries_head e ee
 obtain ⟨M,fM⟩:=u.entries_head f ff
 rw[eL,fM]
 intro es
 exact d (List.cons.inj es).1
theorem AJ1.entries_distinct {h:ℕ} (t:AJ1 K[X] h)
  (good:t.admissible (evalRingHom 0:K[X]→+*K)):
  t.entries.Pairwise (fun a b=>a.1≠b.1):=by
 induction h with
 | zero=>simp[AJ1.entries]
 | succ h ih=>
  change (_::_).Pairwise _
  rw[List.pairwise_cons]
  constructor
  .intro e he
   obtain ⟨c,_,hc⟩:=List.mem_flatMap.mp he
   obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc
   intro eq
   exact c.entries_nonempty_key v hv (List.cons.inj eq).2.symm
  .refine K7 _ _ _ ?_ ?_
   .intro c hc
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (ih c (good.2.2.2 c hc))
    intro a b d e
    exact d (List.cons.inj e).2
   .apply List.Pairwise.imp _ good.2.2.1
    intro c d ne e he f hf
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hf
    intro eq
    exact K6 c d ne v hv w hw (List.cons.inj eq).2
theorem MyO {h:ℕ} (L:List (AJ1 K[X] h))
  (good:∀ t∈L,t.admissible (evalRingHom 0:K[X]→+*K))
  (distinct:L.Pairwise (fun t u=>t.center.eval 0≠u.center.eval 0)):
  (L.flatMap AJ1.entries).Pairwise (fun a b=>a.1≠b.1):=by
 apply K7
 .exact fun t ht=>t.entries_distinct (good t ht)
 .exact List.Pairwise.imp (fun {t u} d=>K6 t u d) distinct
