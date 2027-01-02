import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixForestResultant6407
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 4000000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def aSP (s:K[X]):K[X]:=s/ₘ X
lemma cMa (s:K[X]):s=C (s.eval 0)+X*aSP s:=by
 simpa [aSP,modByMonic_X] using (modByMonic_add_div s X).symm
noncomputable def TJ.acw:{h:ℕ}->TJ K[X] h->K[X]->ℕ
 | 0,t,s=>if t.1.eval 0=s.eval 0 then t.2 else 0
 | _+1,t,s=>if t.1.eval 0=s.eval 0 then
  t.2.1+(t.2.2.map (fun a=>a.acw (aSP s))).sum else 0
private lemma hBX (p:BiPoly K) (y:K):
  afW (tU 0 y p)=p.comp (C (C y)+C (X:K[X])*X):=by
 have z:compRingHom (C (0:K)+X)=RingHom.id (K[X]):=by
  apply RingHom.ext
  intro q
  change q.comp (C (0:K)+X)=q
  simp
 change (tU 0 y p).comp (C (X:K[X])*X)=_
 unfold tU
 rw[z,Polynomial.map_id,comp_assoc,add_comp,C_comp,X_comp]
private abbrev exT:K[X] →+* K:=evalRingHom 0
structure cPY (B:ℕ) (p q:BiPoly K) (cap:ℕ) where
 trees:List (TJ K[X] B)
 admissible: ∀ t∈trees,t.admissible exT
 distinct:trees.Pairwise (fun t u=>exT t.center≠exT u.center)
 mass:(trees.map TJ.mass).sum<=cap
 left: ∀ t∈trees,t.satisfies X p
 right: ∀ t∈trees,t.satisfies X q
 earns: ∀ s:K[X],p.eval s≠0->ulg p q s<=B ->
  (trees.map (fun t=>t.acw s)).sum=ulg p q s
structure fA1 (B:ℕ) (p q:BiPoly K) (cap:ℕ) where
 core:cPY B p q cap
 roots: ∀ y:K,0< B->(residue p).eval y=0->(residue q).eval y=0 ->
  ∃ t∈core.trees,t.center=C y
 exactRoots: ∀ t∈core.trees,∃ y:K,t.center=C y /\
  Oi (tU 0 y p) t.mass/\Oi (tU 0 y q) t.mass /\
  (¬Oi (tU 0 y p) (t.mass+1)\/¬Oi (tU 0 y q) (t.mass+1))
private lemma hTk {A:Type*} (T:Finset A) (f:A->ℕ):
  (T.toList.map f).sum=∑ a∈T,f a:=
 Multiset.sum_map_toList _ _
noncomputable def fq0 (B:ℕ) (p q:BiPoly K) (cap:ℕ)
  (i:p≠0) (F:q≠0)
  (c:(residue p≠0/\(residue p).natDegree<=cap) \/
   (residue q≠0/\(residue q).natDegree<=cap)):
  fA1 B p q cap:=by
 classical
 induction B generalizing p q cap with
 | zero=>
  exact⟨⟨[],by simp,by simp,by simp,by simp,by simp,
   fun _ _ h=>(Nat.eq_zero_of_le_zero h).symm⟩,
   fun _ I=>False.elim (by omega),by simp⟩
 | succ B ih=>
  let f:=if residue p=0 then residue q else residue p
  have Q:f≠0:=by
   unfold f
   split_ifs with z
   ·exact(c.resolve_left (by simp[z])).1
   ·exact z
  let S:=f.roots.toFinset.filter (fun y=>(residue p).eval y=0/\(residue q).eval y=0)
  have g (y:K):y∈S↔(residue p).eval y=0/\(residue q).eval y=0:=by
   constructor
   ·exact fun h=>(Finset.mem_filter.mp h).2
   ·intro h
    apply Finset.mem_filter.mpr
    refine⟨Multiset.mem_toFinset.mpr ((mem_roots Q).mpr ?_),h⟩
    unfold IsRoot f
    split_ifs<;>tauto
  have G (y:S):=l60 p q i F y.val
   ((g y.val).mp y.property).1 ((g y.val).mp y.property).2
  choose m v w props using G
  have d (y:S):
    (residue (v y)≠0/\(residue (v y)).natDegree<=m y) \/
     (residue (w y)≠0/\(residue (w y)).natDegree<=m y):=by
   rcases props y with ⟨_,V,W,G,N,x,_⟩
   exact G.elim (fun t=>Or.inl
    ⟨uxE _ _ _ V t N,uzK _ _ _ N⟩)
    (fun t=>Or.inr ⟨uxE _ _ _ W t x,uzK _ _ _ x⟩)
  let E (y:S):=(ih (v y) (w y) (m y) (props y).2.2.2.2.2.2.1
   (props y).2.2.2.2.2.2.2.1 (d y)).core
  let T (y:S):TJ K[X] (B+1):=(C y.val,m y,(E y).trees)
  let L:=S.attach.toList.map T
  have j (t:TJ K[X] (B+1)) (mem:t∈L): ∃ y:S,T y=t:=by
   obtain⟨y,_,e⟩:=List.mem_map.mp mem
   exact⟨y,e⟩
  refine⟨⟨L,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  ·intro t o
   obtain⟨y,rfl⟩:=j t o
   exact⟨(props y).1,(E y).mass,(E y).distinct,(E y).admissible⟩
  ·rw[List.pairwise_map]
   apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList _)
   intro a b _ _ H
   change (C a.val:K[X]).eval 0≠(C b.val:K[X]).eval 0
   simpa using fun e:a.val=b.val=>H (Subtype.ext e)
  ·let M (y:K):=if l:y∈S then m ⟨y,l⟩ else 0
   have t:(L.map TJ.mass).sum=∑ y∈S,M y:=by
    simp only[L,List.map_map,hTk]
    rw[<-Finset.sum_attach S M]
    apply Finset.sum_congr rfl
    intro y _
    change m y=M y.val
    exact(show M y.val=m ⟨y.val,y.property⟩ from dif_pos y.property).symm
   rw[t]
   rcases c with ⟨r,D⟩ | ⟨u,D⟩
   ·exact(hTl p r S M (fun y l=>by
     rw[show M y=m ⟨y,l⟩ from dif_pos l];exact(props ⟨y,l⟩).2.1)).trans D
   ·exact(hTl q u S M (fun y l=>by
     rw[show M y=m ⟨y,l⟩ from dif_pos l];exact(props ⟨y,l⟩).2.2.1)).trans D
  ·intro t o
   obtain⟨y,rfl⟩:=j t o
   refine⟨v y,?_,(E y).left⟩
   have z:=(props y).2.2.2.2.1
   rw[hBX,<-C_pow] at z
   exact z
  ·intro t o
   obtain⟨y,rfl⟩:=j t o
   refine⟨w y,?_,(E y).right⟩
   have z:=(props y).2.2.2.2.2.1
   rw[hBX,<-C_pow] at z
   exact z
  ·intro s O sc
   have A:(L.map (fun t=>t.acw s)).sum=∑ y∈S.attach,(T y).acw s:=by
    simp[L,List.map_map,hTk,Function.comp_def]
   rw[A]
   by_cases J:s.eval 0∈S
   ·let y:S:=⟨s.eval 0,J⟩
    have n:=(props y).2.2.2.2.2.2.2.2 s (aSP s) (cMa s) O
    rw[Finset.sum_eq_single y]
    ·change (if (C y.val:K[X]).eval 0=s.eval 0 then _ else 0)=_
     rw[if_pos (by simp[y])]
     have I:=(props y).1
     rw[(E y).earns _ n.1 (by omega)]
     exact n.2.symm
    ·intro z _ H
     change (if (C z.val:K[X]).eval 0=s.eval 0 then _ else 0)=0
     rw[if_neg (fun x=>H (Subtype.ext (by simpa [y] using x)))]
    ·simp
   ·rw[Finset.sum_eq_zero]
    ·apply Eq.symm
     apply Nat.eq_zero_of_not_pos
     intro k
     exact J ((g _).mpr ((lq0 p q s O).mp k))
    ·intro y _
     change (if (C y.val:K[X]).eval 0=s.eval 0 then _ else 0)=0
     rw[if_neg (by
      intro x
      have e:y.val=s.eval 0:=by simpa using x
      exact J (e ▸ y.property))]
  ·intro y _ R U
   have P:y∈S:=(g y).mpr ⟨R,U⟩
   refine⟨T ⟨y,P⟩,?_,rfl⟩
   exact List.mem_map.mpr ⟨⟨y,P⟩,by simp,rfl⟩
  ·intro t o
   obtain⟨y,rfl⟩:=j t o
   exact⟨y.val,rfl,(props y).2.1,(props y).2.2.1,(props y).2.2.2.1⟩
end ProximityPrize.SubmissionBinaryLower.Ew
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
section
open Polynomial
open scoped Classical BigOperators
section
variable {R S k:Type*} [CommRing R] [IsDomain R]
 [CommRing S] [IsDomain S] [Field k]
def TJ.map (φ:R→+*S):{h:ℕ}->TJ R h->TJ S h
 | 0,t=>(φ t.1,t.2)
 | _+1,t=>(φ t.1,t.2.1,t.2.2.map (TJ.map φ))
@[simp] theorem TJ.map_center (φ:R→+*S) {h:ℕ} (t:TJ R h):
 (t.map φ).center=φ t.center:=by cases h<;>rfl
@[simp] theorem TJ.map_mass (φ:R→+*S) {h:ℕ} (t:TJ R h):
 (t.map φ).mass=t.mass:=by cases h<;>rfl
@[simp] theorem TJ.map_squareMass (φ:R→+*S) {h:ℕ} (t:TJ R h):
  (t.map φ).aCD=t.aCD:=by
 induction h with
 | zero=>rfl
 | succ h ih=>
  change t.2.1^2+((t.2.2.map (TJ.map φ)).map TJ.aCD).sum=_
  rw[List.map_map]
  have e:(TJ.aCD∘TJ.map φ:TJ R h->ℕ)=TJ.aCD:=by
   funext c
   exact ih c
  rw[e]
  rfl
lemma TJ.ih1 (φ:R→+*S) (r:S→+*k) {h:ℕ} (t:TJ R h)
  (f:t.admissible (r.comp φ)):(t.map φ).admissible r:=by
 induction h with
 | zero=>exact f
 | succ h ih=>
  change 0< t.2.1/\((t.2.2.map (TJ.map φ)).map TJ.mass).sum<=t.2.1 /\
   (t.2.2.map (TJ.map φ)).Pairwise (fun a b=>r a.center≠r b.center) /\
   ∀ c∈t.2.2.map (TJ.map φ),c.admissible r
  refine⟨f.1,?_,?_,?_⟩
  ·rw[List.map_map]
   have e:(TJ.mass∘TJ.map φ:TJ R h->ℕ)=TJ.mass:=by
    funext c
    exact TJ.map_mass φ c
   rw[e]
   exact f.2.1
  ·rw[List.pairwise_map]
   simpa only[TJ.map_center,RingHom.comp_apply] using f.2.2.1
  ·intro c g
   obtain⟨d,hd,rfl⟩:=List.mem_map.mp g
   exact ih d (f.2.2.2 _ hd)
lemma TJ.fGE (φ:R→+*S) (π:R) {h:ℕ} (t:TJ R h)
  (p:R[X]) (a:t.satisfies π p):(t.map φ).satisfies (φ π) (p.map φ):=by
 induction h generalizing p with
 | zero=>
  change aLf (φ π) (φ t.1) 1 t.2 (p.map φ)
  change aLf π t.1 1 t.2 p at a
  unfold aLf at *
  obtain⟨q,e⟩:=a
  refine⟨q.map φ,?_⟩
  have v:=congrArg (Polynomial.map φ) e
  rw[map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_pow,map_pow] at v
  simpa only[map_pow,pow_one] using v
 | succ h ih=>
  obtain⟨q,e,all⟩:=a
  refine⟨q.map φ,?_,?_⟩
  ·have v:=congrArg (Polynomial.map φ) e
   rw[map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,map_pow] at v
   exact v
  ·intro c b
   obtain⟨d,hd,rfl⟩:=List.mem_map.mp b
   exact ih d q (all d hd)
end
section
variable {R k:Type*} [CommRing R] [IsDomain R] [Field k]
local notation (priority:=high) "X" => Polynomial.X
lemma hOx (f g:R[X]) (d e:ℕ) (o:f≠0)
  (m:f.natDegree<=d) (j:g.natDegree<=e) (c:R) (l:ℕ):
  resultant (f*(X-C c)^l) g (d+l) e=
   resultant f g d e*(g.eval c)^l:=by
 let p:R[X]:=(X-C c)^l
 have b:p.natDegree=l:=by simp[p,natDegree_pow]
 have n:(f*p).natDegree=f.natDegree+l:=by
  rw[natDegree_mul o (pow_ne_zero _ (X_sub_C_ne_zero _)),b]
 let k:=d-f.natDegree
 have h:f.natDegree+k=d:=Nat.add_sub_of_le m
 change resultant (f*p) g (d+l) e=_
 calc
  _=resultant (f*p) g ((f.natDegree+l)+k) e:=by congr 1;omega
  _=(-1)^(e*k)*(g.coeff e)^k*resultant (f*p) g (f.natDegree+l) e:=
   resultant_add_left_deg _ _ _ _ _ n.le
  _=(-1)^(e*k)*(g.coeff e)^k*(resultant f g f.natDegree e*(g.eval c)^l):=by
   rw[<-b,resultant_mul_left _ _ _ _ j,b]
   exact congrArg (fun a:R=>(-1)^(e*k)*(g.coeff e)^k*(resultant f g f.natDegree e*a))
    (resultant_X_sub_C_pow_left c g l e j)
  _=_:=by
   rw[<-h,resultant_add_left_deg _ _ _ _ _ le_rfl]
   ring
lemma lP2 (π:R) (B:π≠0)
  (b:R→+*k) (m:b π=0) (o: ∀ x,b x≠0->IsUnit x)
  {h n:ℕ} (F:Fin n->TJ R h)
  (t: ∀ i,(F i).admissible b)
  (a:Pairwise fun i j=>b (F i).center≠b (F j).center)
  (f g:R[X]) (d e:ℕ) (D:0< d) (u:0< e)
  (v:f.natDegree<=d) (s:g.natDegree<=e)
  (q:f≠0) (c:R) (r:IsUnit (g.eval c))
  (l:(∑ i,(F i).mass)<=e)
  (w: ∀ i,(F i).satisfies π f) (y: ∀ i,(F i).satisfies π g):
  π^(∑ i,(F i).aCD)∣resultant f g d e:=by
 let p:R[X]:=(X-C c)^e
 have A:p.natDegree=e:=by simp[p,natDegree_pow]
 have z:(f*p).natDegree<=d+e:=natDegree_mul_le.trans (by rw[A];omega)
 have H:=lP1 π B b m o F t a
  (f*p) g (d+e) e (by omega) u z s (by omega) l
  (fun i=>TJ.mul_right π _ _ p (w i)) y
 change _∣resultant (f*(X-C c)^e) g (d+e) e at H
 rw[hOx f g d e q v s c e] at H
 exact(IsUnit.dvd_mul_right (r.pow e)).mp H
end
end
section
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
section
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
private abbrev red:PowerSeries K →+* K:=PowerSeries.constantCoeff
private abbrev φ:K[X] →+* PowerSeries K:=coeToPowerSeries.ringHom
private lemma eyU:(red:PowerSeries K→+*K).comp φ=evalRingHom 0:=by
 apply RingHom.ext
 intro a
 simp only[RingHom.comp_apply,coeToPowerSeries.ringHom_apply,Polynomial.constantCoeff_coe,
  coe_evalRingHom,coeff_zero_eq_eval_zero]
private lemma f2F (a:PowerSeries K) (h:red a≠0):IsUnit a:=
 PowerSeries.isUnit_iff_constantCoeff.mpr h.isUnit
lemma egm {B:ℕ} {p q:BiPoly K} {d e:ℕ}
  (a:List (TJ K[X] B))
  (k: ∀ t∈a,t.admissible (evalRingHom 0:K[X]→+*K))
  (b:a.Pairwise (fun t u=>t.center.eval 0≠u.center.eval 0))
  (mass:(a.map TJ.mass).sum<=e)
  (left: ∀ t∈a,t.satisfies (X:K[X]) p)
  (right: ∀ t∈a,t.satisfies (X:K[X]) q)
  (s:0< d) (w:0< e)
  (E:p.natDegree<=d) (J:q.natDegree<=e) (G:p≠0)
  (c:K) (m:(residue q).eval c≠0):
  (X:K[X])^((a.map TJ.aCD).sum)∣resultant p q d e:=by
 classical
 let F (i:Fin a.length):=(a.get i).map (φ:K[X]→+*PowerSeries K)
 have f (i:Fin a.length):a.get i∈a:=List.get_mem _ _
 have r (i:Fin a.length):(F i).admissible red:=
  TJ.ih1 (φ:K[X]→+*PowerSeries K) (red:PowerSeries K→+*K)
   (a.get i) (by rw[eyU];exact k _ (f i))
 have o:Pairwise fun i j=>red (F i).center≠red (F j).center:=by
  intro i j A
  have h (i:Fin a.length):red (F i).center=(a.get i).center.eval 0:=by
   rw[TJ.map_center,<-RingHom.comp_apply,eyU]
   rfl
  rw[h,h]
  rcases lt_or_gt_of_ne A with l | l
  ·exact List.pairwise_iff_get.mp b _ _ l
  ·exact Ne.symm (List.pairwise_iff_get.mp b _ _ l)
 have y:(∑ i,(F i).mass)=(a.map TJ.mass).sum:=by
  simp only[F,TJ.map_mass]
  rw[<-List.sum_ofFn]
  congr 1
  exact(List.ofFn_getElem_eq_map a TJ.mass)
 have L:(∑ i,(F i).aCD)=(a.map TJ.aCD).sum:=by
  simp only[F,TJ.map_squareMass]
  rw[<-List.sum_ofFn]
  congr 1
  exact(List.ofFn_getElem_eq_map a TJ.aCD)
 have g:φ (X:K[X])=PowerSeries.X:=Polynomial.coe_X
 have D (i:Fin a.length):(F i).satisfies PowerSeries.X (p.map φ):=by
  rw[<-g]
  exact TJ.fGE φ _ _ _ (left _ (f i))
 have I (i:Fin a.length):(F i).satisfies PowerSeries.X (q.map φ):=by
  rw[<-g]
  exact TJ.fGE φ _ _ _ (right _ (f i))
 have n:p.map φ≠0:=fun z=>G ((Polynomial.map_injective φ (Polynomial.coe_injective K))
   (by simpa only[Polynomial.map_zero] using z))
 have v:red ((q.map (φ:K[X]→+*PowerSeries K)).eval (PowerSeries.C c))=
   (residue q).eval c:=by
  rw[<-eval₂_at_apply (p:=q.map (φ:K[X]→+*PowerSeries K)) red,eval₂_map,eyU,<-eval_map]
  simp
 have H:=lP2 PowerSeries.X PowerSeries.X_ne_zero red
  (by simp) f2F F r o _ _ d e s w (natDegree_map_le.trans E)
  (natDegree_map_le.trans J) n (PowerSeries.C c) (f2F _ (v ▸ m))
  (by rw[y];exact mass) D I
 rw[resultant_map_map,L] at H
 rw[Polynomial.X_pow_dvd_iff]
 intro j x
 simpa only[coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe] using
  (PowerSeries.X_pow_dvd_iff.mp H) j x
lemma cPY.iba {B:ℕ} {p q:BiPoly K} {d e:ℕ}
  (E:cPY B p q e) (b:0< d) (f:0< e)
  (g:p.natDegree<=d) (j:q.natDegree<=e) (h:p≠0)
  (c:K) (a:(residue q).eval c≠0):
  (X:K[X])^((E.trees.map TJ.aCD).sum)∣resultant p q d e:=
 egm E.trees E.admissible E.distinct E.mass E.left E.right
  b f g j h c a
lemma cPY.ia6 {B:ℕ} {p q:BiPoly K} {d e:ℕ}
  (E:cPY B p q d) (b:0< d) (f:0< e)
  (g:p.natDegree<=d) (h:q.natDegree<=e) (j:q≠0)
  (c:K) (a:(residue p).eval c≠0):
  (X:K[X])^((E.trees.map TJ.aCD).sum)∣resultant p q d e:=by
 have H:=egm E.trees E.admissible E.distinct E.mass E.right E.left
  f b h g j c a
 rw[resultant_comm q p e d] at H
 exact(IsUnit.dvd_mul_left (isUnit_one.neg.pow _)).mp H
lemma uAup [Infinite K] (B:ℕ) (p q:BiPoly K) (d e:ℕ)
  (m:0< d) (n:0< e) (g:p.natDegree<=d) (k:q.natDegree<=e)
  (j:p≠0) (l:q≠0) (b:residue p≠0\/residue q≠0):
  ∃ cap,cap<=max d e/\∃ E:fA1 B p q cap,
   (X:K[X])^((E.core.trees.map TJ.aCD).sum)∣resultant p q d e:=by
 have a (s:K[X]) (ne:s≠0): ∃ c,s.eval c≠0:=by
  by_contra! f
  exact ne (zero_of_eval_zero _ f)
 rcases b with h | h
 ·let E:=fq0 B p q d j l (Or.inl ⟨h,natDegree_map_le.trans g⟩)
  obtain⟨c,reg⟩:=a (residue p) h
  exact⟨d,le_max_left _ _,E,E.core.ia6 m n g k l c reg⟩
 ·let E:=fq0 B p q e j l (Or.inr ⟨h,natDegree_map_le.trans k⟩)
  obtain⟨c,reg⟩:=a (residue q) h
  exact⟨e,le_max_right _ _,E,E.core.iba m n g k j c reg⟩
end
section
variable {K:Type*} [Field K] [CharP K 2]
abbrev Event (K:Type*):=List K×ℕ
noncomputable def TJ.entries:{h:ℕ}->TJ K[X] h->List (Event K)
 | 0,t=>[([t.1.eval 0],t.2)]
 | _+1,t=>
  ([t.1.eval 0],t.2.1)::
   t.2.2.flatMap (fun a=>a.entries.map (fun e=>(t.1.eval 0::e.1,e.2)))
def aiG (c:List K) (s:K[X]):Prop:=
 ∀ i:Fin c.length,s.coeff i.val=c.get i
lemma u2w (s:K[X]) (i:ℕ):
  (aSP s).coeff i=s.coeff (i+1):=by
 conv_rhs=>rw[cMa s]
 simp[coeff_add,coeff_X_mul]
lemma us6 (y:K) (c:List K) (s:K[X]):
  aiG (y::c) s↔y=s.eval 0/\aiG c (aSP s):=by
 constructor
 ·intro h
  refine⟨?_,?_⟩
  ·simpa [aiG,coeff_zero_eq_eval_zero] using (h 0).symm
  ·intro i
   rw[u2w]
   exact h i.succ
 ·rintro⟨hy,h⟩ i
  induction i using Fin.cases with
  | zero=>simpa [coeff_zero_eq_eval_zero] using hy.symm
  | succ i=>simpa [u2w] using h i
private lemma diV {A B:Type*} (f:A->List B) (g:B->ℕ) (L:List A):
  ((L.flatMap f).map g).sum=(L.map (fun a=>((f a).map g).sum)).sum:=by
 induction L with
 | nil=>rfl
 | cons x xs ih=>simp[List.flatMap_cons,List.map_append,List.sum_append,ih]
lemma TJ.elp {h:ℕ} (t:TJ K[X] h):
  (t.entries.map (fun e=>e.2^2)).sum=t.aCD:=by
 induction h with
 | zero=>simp[TJ.entries,TJ.aCD]
 | succ h ih=>
  simp only[TJ.entries,TJ.aCD,List.map_cons,List.sum_cons,diV]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rw[List.map_map]
  exact ih c
lemma TJ.emN {h:ℕ} (t:TJ K[X] h) (s:K[X]):
  (t.entries.map (fun e=>if aiG e.1 s then e.2 else 0)).sum=t.acw s:=by
 classical
 induction h generalizing s with
 | zero=>simp[TJ.entries,TJ.acw,aiG,coeff_zero_eq_eval_zero,eq_comm]
 | succ h ih=>
  simp only[TJ.entries,TJ.acw,List.map_cons,List.sum_cons,diV]
  have b:aiG [t.1.eval 0] s↔t.1.eval 0=s.eval 0:=by
   simp[aiG,coeff_zero_eq_eval_zero,eq_comm]
  rw[b]
  let g (e:Event K):=if aiG (t.1.eval 0::e.1) s then e.2 else 0
  have d (c:TJ K[X] h):
    (List.map (fun e=>if aiG e.1 s then e.2 else 0)
     (List.map (fun e=>(t.1.eval 0::e.1,e.2)) c.entries)).sum=(c.entries.map g).sum:=by
   rw[List.map_map]
   rfl
  simp only[d]
  by_cases e:t.1.eval 0=s.eval 0
  ·rw[if_pos e,if_pos e]
   congr 1
   apply congrArg List.sum
   apply List.map_congr_left
   intro c _
   have a:g=fun v=>if aiG v.1 (aSP s) then v.2 else 0:=by
    funext v
    simp[g,us6,e]
   rw[a]
   exact ih c (aSP s)
  ·rw[if_neg e,if_neg e,zero_add]
   have a:g=fun _=>0:=by
    funext v
    simp[g,us6,e]
   simp[a]
lemma TJ.cN9 {h:ℕ} (t:TJ K[X] h):
  ∀ e∈t.entries,e.1≠[]:=by
 cases h
 ·simp[TJ.entries]
 ·intro e a
  change e∈_::_ at a
  rcases List.mem_cons.mp a with rfl | a
  ·simp
  ·obtain⟨c,_,hc⟩:=List.mem_flatMap.mp a
   obtain⟨v,_,rfl⟩:=List.mem_map.mp hc
   simp
lemma TJ.csA {h:ℕ} (t:TJ K[X] h) (e:Event K)
  (a:e∈t.entries): ∃ Tj,e.1=t.center.eval 0::Tj:=by
 cases h with
 | zero=>
  change e∈[([t.1.eval 0],t.2)] at a
  obtain rfl:=List.mem_singleton.mp a
  exact⟨[],rfl⟩
 | succ h=>
  change e∈_::_ at a
  rcases List.mem_cons.mp a with rfl | a
  ·exact⟨[],rfl⟩
  ·obtain⟨c,_,hc⟩:=List.mem_flatMap.mp a
   obtain⟨v,_,rfl⟩:=List.mem_map.mp hc
   exact⟨v.1,rfl⟩
lemma TJ.dw5 {h:ℕ} (t:TJ K[X] h)
  (a:t.admissible (evalRingHom 0:K[X]→+*K)):
  ∀ e∈t.entries,0< e.2:=by
 induction h with
 | zero=>
  intro e b
  change e∈[([t.1.eval 0],t.2)] at b
  obtain rfl:=List.mem_singleton.mp b
  exact a
 | succ h ih=>
  intro e b
  change e∈_::_ at b
  rcases List.mem_cons.mp b with rfl | b
  ·exact a.1
  ·obtain⟨c,ct,hc⟩:=List.mem_flatMap.mp b
   obtain⟨v,vc,rfl⟩:=List.mem_map.mp hc
   exact ih c (a.2.2.2 _ ct) v vc
private lemma hOB {A B:Type*} (g:B->B->Prop)
  (L:List A) (f:A->List B) (e: ∀ a∈L,(f a).Pairwise g)
  (d:L.Pairwise (fun a b=> ∀ x∈f a,∀ y∈f b,g x y)):
  (L.flatMap f).Pairwise g:=by
 induction L with
 | nil=>simp
 | cons a L ih=>
  rw[List.flatMap_cons,List.pairwise_append]
  refine⟨e _ (by simp),ih (fun c h=>e c (by simp[h])) (List.pairwise_cons.mp d).2,?_⟩
  intro x j y k
  obtain⟨c,cl,cy⟩:=List.mem_flatMap.mp k
  exact(List.pairwise_cons.mp d).1 c cl x j y cy
private lemma hIL {h:ℕ} (t u:TJ K[X] h)
  (d:t.center.eval 0≠u.center.eval 0) (e:Event K) (a:e∈t.entries)
  (f:Event K) (c:f∈u.entries):e.1≠f.1:=by
 obtain⟨L,eL⟩:=t.csA e a
 obtain⟨M,fM⟩:=u.csA f c
 rw[eL,fM]
 intro b
 exact d (List.cons.inj b).1
lemma TJ.fAB {h:ℕ} (t:TJ K[X] h)
  (g:t.admissible (evalRingHom 0:K[X]→+*K)):
  t.entries.Pairwise (fun a b=>a.1≠b.1):=by
 induction h with
 | zero=>simp[TJ.entries]
 | succ h ih=>
  change (_::_).Pairwise _
  rw[List.pairwise_cons]
  constructor
  ·intro e l
   obtain⟨c,_,k⟩:=List.mem_flatMap.mp l
   obtain⟨v,hv,rfl⟩:=List.mem_map.mp k
   intro j
   exact c.cN9 v hv (List.cons.inj j).2.symm
  ·refine hOB _ _ _ ?_ ?_
   ·intro c k
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (ih c (g.2.2.2 c k))
    intro a b d e
    exact d (List.cons.inj e).2
   ·apply List.Pairwise.imp _ g.2.2.1
    intro c d n e l f m
    obtain⟨v,hv,rfl⟩:=List.mem_map.mp l
    obtain⟨w,hw,rfl⟩:=List.mem_map.mp m
    intro j
    exact hIL c d n v hv w hw (List.cons.inj j).2
lemma hKt {h:ℕ} (L:List (TJ K[X] h))
  (e: ∀ t∈L,t.admissible (evalRingHom 0:K[X]→+*K))
  (c:L.Pairwise (fun t u=>t.center.eval 0≠u.center.eval 0)):
  (L.flatMap TJ.entries).Pairwise (fun a b=>a.1≠b.1):=by
 apply hOB
 ·exact fun t f=>t.fAB (e t f)
 ·exact List.Pairwise.imp (fun{t u} d=>hIL t u d) c
