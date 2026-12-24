import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertPrice51

set_option Elab.async false
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
theorem flexible60 {D:I→I→ℝ} {a p r t:I→ℝ} {V c η e res:ℝ}
 (sym:∀i j,D i j=D j i)
 (vr:∀i,potential D r i=a i) (vt:∀i,potential D t i=1)
 (bill:∑i,(3*a i+V+c*p i)*r i≤res)
 (ect:∑i,(3*a i+V+c*p i)*t i≤e)
 (le:c≤6*η)
 (cov:∀u:I→ℝ,0≤η^2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+V*∑i,t i+c*∑i,t i*p i≤e ∧
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-res-3*z^2*∑i,∑j,D i j≤
  3*η^2+(6*η-c)*∑i,r i*p i-V*∑i,r i+
   6*l*((∑i,r i)-z*Fintype.card I+η*∑i,t i*p i)+3*l^2*∑i,t i:=by
 have dual:(∑i,a i*t i)=∑i,r i:=by
  simp only[←vr,potential,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
   _=potential D t j*r j:=by
    simp only[potential,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw[sym i j]; ring
   _=_:=by rw[vt,one_mul]
 constructor
 ·apply le_trans _ ect
  rw[←dual]
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by ring))
 intro z l
 let v:=fun i=>r i+l*t i
 have ve (i:I):potential D v i=a i+l:=by
  calc
   _=potential D r i+l*potential D t i:=by
    simp only[potential,v,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
   _=_:=by rw[vr,vt,mul_one]
 have hit:(∑i,v i*p i)=(∑i,r i*p i)+l*∑i,t i*p i:=by
  simp only[v,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
 have pay:(∑i,(3*(a i+l)+c*p i)*v i) ≤
   res+(6*l-V)*∑i,r i+3*l^2*∑i,t i+c*l*∑i,t i*p i:=by
  rw[show (6*l-V)*∑i,r i=(3*l-V)*∑i,r i+3*l*∑i,a i*t i by rw[dual];ring]
  apply le_trans _ (add_le_add_left (add_le_add_left (add_le_add_left bill _) _) _)
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by unfold v; ring))
 have h:=tangent v sym ve c _ _ η z hit.le pay le cov
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c:ℕ}
theorem flexPos60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η:ℝ) (le:(c:ℝ)≤6*η):
  ∃R T H U:ℝ,0≤R∧0≤T∧0≤H∧0≤U∧H≤R∧H≤w∧U≤T∧U≤1 ∧
   3*R+V*T+c*U≤e ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2+(6*η-c)*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨β,hβ⟩:=v.chargeExtra m pos vert.2 rp mr vert.1
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (fun _=>⟨β,hβ⟩)
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).absorbZeroPlus (v.tag m pos) hβ
 have pu (i:I):(p i:ℝ)≤1:=by
  rcases trial with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split <;>norm_num
 have bd (s:I→ℝ) (sn:∀i,0≤s i):∑i,s i*p i≤∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i≤(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i≤(1:ℝ):=by
  rcases trial with q|⟨T,_,_,eq⟩
  ·simp[q]
  let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,eq]
  apply mul_le_mul_of_nonneg_right _ (tn i)
  split
  case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
  rename_i e
  have one:(1:ℝ)≤(M i:ℝ):=by exact_mod_cast pos i
  rw[Nat.cast_one]
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,one,?_⟩
  change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
  rw[←map_mul,←map_mul,←map_sub]
  have dvd:X^1∣T*Q i-1*P i:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
   exact sub_eq_zero.mpr e.symm
  simpa using atLeast m dvd
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,bd t tn,th,?_⟩
 apply flexible60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V)
  (fun _ _=>Point.sym _ _) lv tv _ _ le cov
 ·apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
 ·rw[Fintype.card_fin] at tc
  apply le_trans _ tc
  apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
end Inputs
def zFlex60 (e:ℕ):ℝ:=if e=13 then 151/20 else 9
def etaFlex60 (e:ℕ):ℝ:=if e=13 then 58/25 else 33/10
def recovery60 (e:ℕ):ℝ:=if e=13 then 801/100 else if e=14 then 1741/100 else 23/2
theorem flexBound60 {e g:ℕ} (lo:13≤e) (he:e≤15) (hg:0<g)
 {R T H U S:ℝ} (un:0≤U)
 (hr:H≤R) {F:ℝ} (fnn:0≤F) (hw:H≤3∨2≤g∨14≤F) (ut:U≤T) (uo:U≤1)
 (vol:3*R+2*(g:ℝ)*T+U≤e)
 (bound:∀l:ℝ,S≤2-18*etaFlex60 e+recovery60 e*g+(6*etaFlex60 e-1)*H-2*g*R+
   6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):S≤F:=by
 by_cases small:g≤3
 ·have smallcase (g1:g=1):S≤F:=by
   subst g
   interval_cases e
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
    rcases hw with hw|hw
    ·linarith only[bound (1/5),vol,un,hr,hw,ut,uo,fnn]
    ·linarith only[bound (7/20),vol,un,hr,hw,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
    rcases hw with hw|hw
    ·linarith only[bound (27/20),vol,un,hr,hw,ut,uo,fnn]
    ·linarith only[bound (61/30),vol,un,hr,hw,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
    rcases hw with hw|hw
    ·linarith only[bound (27/25),vol,un,hr,hw,ut,uo,fnn]
    ·linarith only[bound (17/10),vol,un,hr,hw,ut,uo,fnn]
  rcases show g=1∨g=2∨g=3 by omega with h|rfl|rfl
  ·exact smallcase h
  ·interval_cases e
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (9/10),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (27/10),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (71/30),vol,un,hr,ut,uo,fnn]
  ·interval_cases e
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (19/20),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (101/30),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (71/30),vol,un,hr,ut,uo,fnn]
 have gg:(4:ℝ)≤g:=by exact_mod_cast (by omega:4≤g)
 have gn:0≤(g:ℝ):=by positivity
 have h:=bound (2*g/3)
 have k:=mul_le_mul_of_nonneg_left ut gn
 have gv:=mul_le_mul_of_nonneg_left vol gn
 interval_cases e
 all_goals norm_num[zFlex60,etaFlex60,recovery60] at h vol gv;linarith only[h,hr,vol,k,un,gg,fnn,gv]
def scope60 (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ):ℝ:=
 let z:ℝ:=zFlex60 e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)+29-3*(etaFlex60 e+3)^2+
 recovery60 e*g-((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (capW a p g 1) i j)
theorem thick60 [Nonempty I] [Infinite L] {h B:L[X][X]} {e g w:ℕ}
  {P Q:I→ L[X]} {a p:I→ℕ} (r:Repair h B e P Q a p w (2*g) (0+1) 0)
  (hg:0<g) (lo:13≤e) (he:e≤15) {F:ℝ} (fnn:0≤F) (hw:w≤3∨2≤g∨14≤F):scope60 h B e P Q a p g≤F:=by
 have cap (i:I):3*a i+2*g+(0+1)*p i≤capW a p g 1 i:=by unfold capW capV; omega
 have pm (i:I):p i≤capW a p g 1 i:=by unfold capW capV; omega
 have hv:0<2*g:=by omega
 obtain ⟨_,bn⟩:=r.extra hv
 have v:=r.inputs cap
 have hs:Seal h (C (X^0)*B) 4 e P Q a (demand a p (2*g) (0+1)):=by
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have en:((0+1:ℕ):ℝ)≤6*etaFlex60 e:=by unfold etaFlex60;split<;>norm_num
 obtain ⟨R,T,H,U,_,_,_,un,hr,hwt,ut,uo,vol,bd⟩:=v.flexPos60 (fun i=>by have:=cap i; omega) pm r.trial
  (c:=0+1) (V:=2*g) (fun _=>rfl) ⟨by simpa using bn,hs⟩ (etaFlex60 e) en
 norm_num at vol
 refine flexBound60 lo he hg un hr fnn (hw.imp_left (fun x=> hwt.trans (by exact_mod_cast x))) ut uo vol ?_
 intro l
 have b:=bd (zFlex60 e/Fintype.card I) l
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at b
 rw[pow_zero,map_one,one_mul] at b
 norm_num at b
 unfold scope60
 linarith only[b]
theorem regular60 [Nonempty I] [Infinite L] {h B:L[X][X]} {e g u:ℕ}
  {P Q:I→ L[X]} {a p:I→ℕ} (r:Repair h B e P Q a p 3 (2*g) (u+1) u)
  (hu:u≤1) (lo:13≤e) (he:e≤15):scope60 h B e P Q a p g≤0:=by
 have cap (i:I):3*a i+2*g+(u+1)*p i≤capW a p g 1 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) (show u+1≤2 by omega)
  omega
 have pm (i:I):p i≤capW a p g 1 i:=by unfold capW capV; omega
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·have rate:=r.tariff cap pm (etaFlex60 e) (zFlex60 e/Fintype.card I)
    (by push_cast;unfold etaFlex60;split<;>linarith only[show (u:ℝ)≤1 by exact_mod_cast hu])
  unfold scope60
  interval_cases e<;>norm_num[etaFlex60] at rate ⊢<;>linarith only[rate,show (u:ℝ)≤1 by exact_mod_cast hu]
 have eq: u=0:=(r.extra (by omega)).1
 subst u
 exact thick60 r hg lo he le_rfl (.inl le_rfl)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
section
variable {I:Type} [Fintype I] {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b:ℕ}
theorem hueScope60 [Infinite L] [Nonempty I] (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (hi:c≤3*d+1)
  (trial:Trial H 4 P Q p w) (u:Cluster P Q p b)
  (η ζ z:ℝ) (qz:z=zFlex60 e) (hz:η=etaFlex60 e)
  (le:(c:ℝ)≤6*η+6*ζ)
  (exceed:(6*ζ≤(c:ℝ))∨∀i,p i=0→ shade a d i=0):
  scope60 h B e P Q a p 0≤6*z*(d-ζ)-(d:ℝ)*e +
   29-3*(η+3)^2+3*((η+ζ)^2+(b:ℝ)*ζ^2)-((c:ℝ)-6*η-6*ζ)*w:=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pm (i:I):0< capW a p 0 1 i:=by unfold capW capV;have:=eq i;omega
 have zf:=(hueWall (p:=p) v fac pr fixed unit lo hi).hue51 (c:=c)
  pm trial u (fun _=>rfl) η ζ (z/Fintype.card I) le exceed
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 subst η
 subst z
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
 have x:=div_mul_cancel₀ (zFlex60 e) n
 linarith only[zf,congrArg (fun t:ℝ=>t*d) x,congrArg (fun t:ℝ=>t*ζ) x]
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
  {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ}
def tag60 (e:ℕ):ℝ:=max (14-(e:ℝ)) 0
theorem tag60nn (top:e≤15):0≤tag60 e:=by
 exact le_max_right _ _
def debt60 (e d:ℕ) (deep peak:Prop):ℝ:=
 if d=0 then 22 else if d=1 then (if peak then 40 else (if e=13 then 33 else if e=14 then 182/5 else 40)) else if deep then (if e=13 then 33 else if e=14 then 182/5 else 40)*d
 else if d=2 then (if e=13 then 33 else if e=14 then 182/5 else 40) else (if e=13 then 33 else if e=14 then 182/5 else 40)/3*(3*(d:ℝ)-4)

end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c:ℕ}
open B6407Prefix
theorem testTrial63 [Infinite L] {f:L[X][X]} {x:L} {s:ℕ} (fd:f.natDegree≤s)
 (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
 (no:¬OrdinaryOrder (f.comp (C (C x)+X)) 5):
 Trial f s P Q p 4:=by
 let G:=blow (f.comp (C (C x)+X))
 have bad:¬C ((X:L[X])^5)∣G:=by
  intro dv
  apply no
  rw[C_dvd_iff_dvd_coeff] at dv
  intro i j ij
  have v:=dv j
  unfold G at v
  rw[blow_coeff] at v
  have u:=X_pow_dvd_iff.mp v (i+j) ij
  rwa [coeff_X_pow_mul] at u
 obtain ⟨j,T,fac,pr⟩:=primitiveFactor (show G≠0 by intro z;apply bad;rw[z];exact dvd_zero _)
 have jl:j<5:=by
  by_contra! hj
  apply bad
  rw[fac]
  obtain ⟨z,zv⟩:=pow_dvd_pow (X:L[X]) hj
  rw[zv,map_mul,mul_assoc]
  exact dvd_mul_right _ _
 obtain ⟨r,ne⟩:∃r:L,(T.eval (C r)).eval 0≠0:=by
  by_contra! z
  apply pr
  apply eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro u _
  change (T.map (evalRingHom 0)).eval u=eval u (0:L[X])
  have eq:(T.map (evalRingHom 0)).eval u=(T.eval (C u)).eval 0:=by
   simpa using eval_map_apply (p:=T) (evalRingHom 0) (C u)
  rw[eq,z,eval_zero]
 let W:=C x+X*C r
 have we:W.eval 0=x:=by simp[W]
 have ex:f.eval W=X^j*T.eval (C r):=by
  have eq:G.eval (C r)=f.eval W:=by
   change ((f.comp (C (C x)+X)).comp (C X*X)).eval (C r)=_
   simp only [W,eval_comp,eval_add,eval_C,eval_X,eval_mul]
  rw[←eq,fac,eval_mul,eval_C]
 have he:¬X^5∣f.eval W:=by
  rw[ex]
  intro dv
  apply ne
  have u:X^j*X∣X^j*T.eval (C r):=by
   rw[←pow_succ]
   exact dvd_trans (pow_dvd_pow _ jl) dv
  rw[←coeff_zero_eq_eval_zero,←X_dvd_iff]
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp u
 have hn:f.eval W≠0:=by intro z;apply he;rw[z];exact dvd_zero _
 have hc:(f.eval W).rootMultiplicity 0≤4:=by
  by_contra! u
  apply he
  simpa using (le_rootMultiplicity_iff (a:=(0:L)) hn).mp u
 exact .inr ⟨W,by rwa [form_one _ _ _ fd],by rwa [form_one _ _ _ fd],
  fun i=>by rw[we,hit]⟩

theorem joint63 {Γ:Type} (r:Paths Γ) (y:I→Γ) {l t:I→ℝ} {D c:ℝ} {s:Γ}
 (dn:0≤D) {J:Type} [Fintype J] (H:r.hit y (fun i=>r.run y l (y i)+D*r.run y t (y i)) s c J):
 r.run y (fun i=>l i+D*t i) s≤c:=by
 obtain ⟨b,_,be,hb⟩:=r.absorb y H
 have sw (a:I→ℝ):(∑i,r.run y a (y i)*b i)=r.run y a s:=by
  simp only[Paths.run,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw[r.sym s,←be j]
  unfold Paths.run
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw[r.sym (y i)]
  ring
 simp only[add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum] at hb
 rw[sw l,sw t] at hb
 simpa only[Paths.run,mul_add,mul_left_comm _ D,Finset.sum_add_distrib,←Finset.mul_sum] using hb
theorem upperTrial63 [Infinite L] {g₀:L[X][X]} {d₀:ℕ} (t:Trial g d P Q p w)
  (v:Inputs g₀ B d₀ e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) {R:ℝ} (rp:0< R)
  {u:ℝ} (un:0≤ u) {r:I→ℝ} (rn:∀i,0≤ r i)
  (ru:∀s,(Point.paths m).run (v.tag m pos) r s ≤
    m.val h.z+u+∑j,s.depth (h.points R rp j)):
  ∑i,r i*p i≤ w+u:=by
 rcases t with q|⟨T,tn,td,eq⟩
 ·simp[q];positivity
 let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
   Or.inr (normalized m (by simp))⟩,1,one_pos⟩
 have ns:form (g.map ι) d s.pt.x s.pt.y≠0:=by
  change form (g.map ι) d (ι T) (ι 1)≠0
  rw[← form_map];exact inj0 tn
 have q:m.val h.z+∑j,s.depth (h.points R rp j)≤(w:ℝ):=by
  apply (h.upper _ _ rp ns).trans
  change m.val (form (g.map ι) d (ι T) (ι 1))≤_
  rw[←form_map,m.pol tn];exact_mod_cast td
 apply le_trans _ ((ru s).trans (by linarith only[q]))
 apply Finset.sum_le_sum
 intro i _
 rw[mul_comm,eq]
 apply mul_le_mul_of_nonneg_right _ (rn i)
 split
 case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
 rename_i e
 have one:(1:ℝ)≤(M i:ℝ):=by exact_mod_cast pos i
 rw[Nat.cast_one]
 apply (Point.spec _ _ _).mpr
 refine ⟨le_rfl,one,?_⟩
 change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
 rw[←map_mul,←map_mul,←map_sub]
 have dvd:X^1∣T*Q i-1*P i:=by
  rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
  exact sub_eq_zero.mpr e.symm
 simpa using atLeast m dvd
theorem fifthPos60 [Infinite L] {D b:ℕ} (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+(3*D+1))
  {f:L[X][X]} (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i+D)∣form f 5 (P i) (Q i)) (cl:Cluster P Q p b)
  (η:ℝ) (le:0≤6*η):
  ∃R T H U:ℝ,H≤w∧U≤1∧T≤(b:ℝ)+1∧H≤R∧U≤T∧3*R+3*(D:ℝ)*T≤15 ∧
   (∀{f':L[X][X]} {s:ℕ},f'.natDegree≤s→
     (∀i,X^(a i+D)∣form f' s (P i) (Q i))→Trial f' s P Q p 4→H+D*U≤4) ∧
   0≤R ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2+6*η*H-(3*(D:ℝ)+1)*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨F⟩:=fac_any m (show f≠0 by intro z;apply fp;rw[z,Polynomial.map_zero]) fd
 have bf:(Point.paths m).basal (v.tag m pos) (fun i=>(a i:ℝ)+D) (F.points R rp):=by
  intro u
  refine ⟨F.points R rp,?_,le_rfl⟩
  rw[←F.noCost fd fp]
  intro i _
  have cap:(a i:ℝ)+D≤(M i:ℝ):=by
   have:=v.cap i
   rw[ks] at this
   exact_mod_cast (by omega:a i+D≤M i)
  apply F.lower (v.tag m pos i) (inj0 (v.qn i)) _ rp cap (cap.trans (mr i))
  have r0:=atLeast m (pay i)
  rw[form_map] at r0
  push_cast at r0
  exact r0
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (v.chargeVert m pos h rp mr)
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).absorbZeroPlus (v.tag m pos) bf
 have pu (i:I):(p i:ℝ)≤1:=by
  rcases trial with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split <;>norm_num
 have bd (s:I→ℝ) (sn:∀i,0≤s i):∑i,s i*p i≤∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i≤(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i≤(1:ℝ):=by
  rcases trial with q|⟨T,_,_,eq⟩
  ·simp[q]
  let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,eq]
  apply mul_le_mul_of_nonneg_right _ (tn i)
  split
  case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
  rename_i e
  have one:(1:ℝ)≤(M i:ℝ):=by exact_mod_cast pos i
  rw[Nat.cast_one]
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,one,?_⟩
  change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
  rw[←map_mul,←map_mul,←map_sub]
  have dvd:X^1∣T*Q i-1*P i:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
   exact sub_eq_zero.mpr e.symm
  simpa using atLeast m dvd
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 have two:∑i,t i≤(b:ℝ)+1:=by
  have gr:=cl.gram v.pq pos 0 (-1) t
  rw[eq] at gr
  have vt (i:I):(∑j,(Point.paths m).d (v.tag m pos i) (v.tag m pos j)*t j)=1:=tv i
  simp only[vt,mul_one,zero_mul,zero_add,mul_neg,Finset.sum_neg_distrib,Nat.cast_one] at gr
  linarith only[gr]
 let res:ℝ:=(resultant g B d e).rootMultiplicity 0
 have bill:(∑i,(3*(a i:ℝ)+3*D+0*p i)*l i)≤res-∑i,l i:=by
  rw[le_sub_iff_add_le,←Finset.sum_add_distrib]
  apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  unfold res
  linarith only[eq]
 have ect:(∑i,(3*(a i:ℝ)+3*D+0*p i)*t i)≤15:=by
  rw[Fintype.card_fin] at tc
  norm_num at tc
  convert mul_le_mul_of_nonneg_left tc (by norm_num:(0:ℝ)≤3) using 1
  ·rw[Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i _=>by ring)
  norm_num
 have a0:=flexible60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=3*(D:ℝ)) (c:=0)
  (fun _ _=>Point.sym _ _) lv tv bill ect le cov
 have cap4 {F₀:L[X][X]} {s:ℕ} (fd₀:F₀.natDegree≤s)
   (pay₀:∀i,X^(a i+D)∣form F₀ s (P i) (Q i)) (trial₀:Trial F₀ s P Q p 4):
   (∑i,l i*p i)+(D:ℝ)*(∑i,t i*p i)≤4:=by
  by_cases fn:F₀=0
  ·rcases trial₀ with all|⟨T,nt,_⟩
   ·simp[all]
   exact False.elim (nt (by rw[form_one _ _ _ fd₀,fn,eval_zero]))
  obtain ⟨G⟩:=fac_any m fn fd₀
  have nn(i:I):0≤l i+(D:ℝ)*t i:=add_nonneg (ln i) (mul_nonneg (by positivity) (tn i))
  have info(u:Point m):(Point.paths m).run (v.tag m pos) (fun i=>l i+(D:ℝ)*t i) u≤
   m.val G.z+0+∑j,u.depth (G.points R rp j):=by
   rw[add_zero]
   apply joint63 (Point.paths m) (v.tag m pos) (J:=Fin s) (by positivity)
   refine ⟨m.val G.z,G.points R rp,G.nn,?_,le_rfl⟩
   intro i _
   simp only[lv i,tv i,mul_one]
   have cap:(a i:ℝ)+D≤(M i:ℝ):=by
    have:=v.cap i
    rw[ks] at this
    exact_mod_cast (by omega:a i+D≤M i)
   apply G.lower (v.tag m pos i) (inj0 (v.qn i)) _ rp cap (cap.trans (mr i))
   have r0:=atLeast m (pay₀ i)
   rw[form_map] at r0
   push_cast at r0
   exact r0
  have est:=upperTrial63 trial₀ v m pos G rp (u:=0) le_rfl nn info
  simp only[Nat.cast_ofNat,add_zero,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum] at est
  exact est
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,lh,th,two,bd l ln,bd t tn,by simpa using a0.1,@cap4,Finset.sum_nonneg (fun i _=>ln i),?_⟩
 intro z l0
 change _-res-_≤_
 linarith only[a0.2 z l0]
end Inputs
variable {h H B f:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p:I→ℕ} {x:L}
variable [Infinite L] [Nonempty I]
theorem fifthQuote60 (v:Wall h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p 2) (cl:Cluster P Q p 1)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  scope60 h B e P Q a p 0≤14-(e:ℝ):=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have zf:=(hueWall (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).fifthPos60 (D:=1)
  pos pm trial (fun _=>rfl) fd fp (fun i=>by simpa only [eq i] using pay i)
  cl (etaFlex60 e) (by unfold etaFlex60;split<;>norm_num)
 obtain ⟨r,t,u,z,hu,hz,ht,_,_,hr,_,_,paid⟩:=zf
 have h:=paid (zFlex60 e/Fintype.card I) 1
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,one_mul]
 norm_num at hu ht hr h
 have d:=div_mul_cancel₀ (zFlex60 e) n
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*zFlex60 e by rw[mul_assoc,d]]
 interval_cases e<;>norm_num[zFlex60,etaFlex60] at h ⊢<;>linarith only[hu,hz,ht,hr,h]
theorem heavyQuote62 {d w b D:ℕ} (hd:D≤d) (dp:0<d) (q:(D=1∧d=1∧w≤4)∨(D=3∧w=3)) (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p w) (cl:Cluster P Q p b)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  scope60 h B e P Q a p 0≤(if e=13 then 33 else 40)*(d:ℝ)-
    (if D=3 then (if e=13 then 33 else 40)/3*4 else 0):=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have zf:=(hueWall (p:=p) (c:=3*D+1) v fac pr fixed unit dp (by omega)).fifthPos60 (D:=D)
  pos pm trial (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show shade a d i+D≤a i by have:=eq i;omega)) (pay i))
  cl (etaFlex60 e) (by unfold etaFlex60;split<;>norm_num)
 obtain ⟨R,T,A,U,hu,hz,_,ar,tu,hr,_,_,paid⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have dz:=div_mul_cancel₀ (zFlex60 e) n
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*zFlex60 e*d by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 rcases q with ⟨rfl,rfl,l⟩|⟨rfl,rfl⟩
 ·have h:=paid (zFlex60 e/Fintype.card I) (3/2)
  rw[dz] at h
  have h4:A≤4:=hu.trans (by exact_mod_cast l)
  interval_cases e<;>norm_num[zFlex60,etaFlex60] at h hr ⊢<;>linarith only[h,h4,ar,hz,hr,tu]
 have h:=paid (zFlex60 e/Fintype.card I) 2
 rw[dz] at h
 have hl:0≤(d:ℝ):=by positivity
 interval_cases e<;>norm_num[zFlex60,etaFlex60] at h hu hr ⊢<;>linarith only[h,hu,ar,hz,hr,tu,hl]
theorem jointQuote63 {d w b:ℕ} (dp:0<d) (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p w) (cl:Cluster P Q p b)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (test:Trial f 5 P Q p 4∨Trial h 4 P Q p 4)
  (payh:∀i,X^(a i)∣form h 4 (P i) (Q i)):
  scope60 h B e P Q a p 0≤2*(d:ℝ)+109/5:=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have zf:=(hueWall (p:=p) (c:=3*d+1) v fac pr fixed unit dp (by omega)).fifthPos60 (D:=d)
  pos pm trial (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show shade a d i+d≤a i by have:=eq i;omega)) (pay i))
  cl (etaFlex60 e) (by unfold etaFlex60;split<;>norm_num)
 obtain ⟨R,T,A,U,hu,hz,_,ar,tu,hr,cap4,rn,paid⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have dz:=div_mul_cancel₀ (zFlex60 e) n
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*zFlex60 e*d by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 have joint:A+(d:ℝ)*U≤4:=by
  rcases test with tf|th
  ·exact cap4 fd (fun i=>by rw[←eq i];exact pay i) tf
  exact cap4 v.hd.le (fun i=>by rw[←eq i];exact payh i) th
 have bb:=paid (zFlex60 e/Fintype.card I) d
 rw[dz] at bb
 have dn:0≤(d:ℝ):=by positivity
 have vv:=mul_le_mul_of_nonneg_left hr dn
 interval_cases e<;>norm_num[zFlex60,etaFlex60] at bb ⊢<;>linarith only[bb,joint,vv,rn,dn]
theorem paintFour60 {x:L} {w d:ℕ} {z:ℝ}
  (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (he:13≤ e) (top:e≤15)
  (deep:Prop) (trial:Trial H 4 P Q p w) (wh:w=4∨w=3) (wd:1<d→w=4→deep)
  (paint:Paint P Q p H x d) (hz:z=zFlex60 e)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (peak:Prop) (pk:peak→d≤1)
  (test:¬peak→Trial f 5 P Q p 4∨Trial h 4 P Q p 4)
  (payh:∀i,X^(a i)∣form h 4 (P i) (Q i)):
  scope60 h B e P Q a p 0≤tag60 e+debt60 e d deep peak:=by
 obtain ⟨v',_,_⟩:=v.reduce fac
 have nn:=tag60nn (e:=e) top
 have work {b:ℕ} (u:Cluster P Q p b):scope60 h B e P Q a p 0≤tag60 e+debt60 e d deep peak:=by
  by_cases huge:peak
  ·have eq:d=1:=by have:=pk huge;omega
   subst d
   have fee:=heavyQuote62 (D:=1) le_rfl lo (.inl ⟨rfl,rfl,by omega⟩) v fac pr fixed unit he top trial u fd fp pay
   norm_num[debt60,huge] at fee ⊢
   split_ifs at fee<;>linarith only[fee,nn]
  have fee:=jointQuote63 lo v fac pr fixed unit he top trial u fd fp pay (test huge) payh
  have dl:(1:ℝ)≤d:=by exact_mod_cast lo
  by_cases sm:d≤2
  ·interval_cases d<;>norm_num[debt60,huge] at fee ⊢<;>split_ifs<;>linarith only[fee,nn]
  have dl3:(3:ℝ)≤d:=by exact_mod_cast (by omega:3≤d)
  norm_num[debt60,lo.ne',show d≠1 by omega,show d≠2 by omega]
  split_ifs<;>linarith only[fee,dl3,nn]
 rcases paint.classes v' with ⟨_,⟨u⟩|⟨⟨u⟩,_⟩⟩|⟨_,⟨u⟩,_⟩
 ·exact work u.some
 ·exact work u
 exact work u
section
variable {h H B f:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p:I→ℕ} {x:L}
variable [Infinite L] [Nonempty I]
theorem twoQuote60 (v:Wall h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p 2) (cl:Cluster P Q p 2)
  (miss:∀i,p i=0→shade a 1 i=0):
  scope60 h B e P Q a p 0≤14-(e:ℝ):=by
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (zFlex60 e) n
 by_cases bn:B.map (evalRingHom 0)≠0
 ·have bound0:Seal H B 4 e P Q (shade a 1) (fun i=>shade a 1 i+4):=by
   intro i
   let y:=(P i).eval 0/(Q i).eval 0
   obtain ⟨A,deg,pay⟩:=fixed y
   refine ⟨_,deg,by rw[add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    ?_,fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
   ·simp[fac]
   intro j meet
   have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
   apply dvd_trans _ (pay j act)
   apply pow_dvd_pow
   have:=eq j
   dsimp only
   omega
  have zf:=(hueWall (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).tangentPos
    (V:=4) (c:=0) pos pm trial (fun _=>by simp) (fun _=>⟨bn,bound0⟩)
    (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
  rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at zf
  rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*zFlex60 e by rw[mul_assoc,d]]
  rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((4:ℕ):ℝ)/3))=8*zFlex60 e by
    rw[←mul_assoc,mul_assoc 6,d];norm_num;ring] at zf
  interval_cases e<;>norm_num[zFlex60,etaFlex60] at zf ⊢<;>linarith only[zf]
 have dv:C X∣B:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,not_ne_iff.mp bn,coeff_zero]
 obtain ⟨B',be⟩:=dv
 have rn:=v'.rn
 rw[be,resultant_C_mul_right] at rn
 have rn':resultant H B' 4 e≠0:=by intro z;simp[z] at rn
 have rd:(resultant H B 4 e).rootMultiplicity 0=(resultant H B' 4 e).rootMultiplicity 0+4:=by
  rw[be,resultant_C_mul_right]
  simpa [mul_comm] using ord_add51 rn' 4
 have bd:B'.natDegree≤e:=by
  have b:=v.bd
  rwa [be,natDegree_C_mul X_ne_zero] at b
 have st:Inputs H B' 4 e P Q (shade a 1) (fun i=>shade a 1 i+3) (capW a p 0 1):=by
  refine ⟨v'.hd.le,v'.hn,bd,rn',Or.inl pr,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
  ·intro i
   unfold capW capV
   have:=eq i
   omega
  intro i
  let y:=(P i).eval 0/(Q i).eval 0
  obtain ⟨A,deg,pay⟩:=fixed y
  have ea:B+h*A=C X*(B'+H*A):=by rw[be,fac,pow_one];ring
  rw[ea,natDegree_C_mul X_ne_zero] at deg
  refine ⟨_,deg,by rw[add_sub_cancel_left];exact dvd_mul_right _ _,
   fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
  intro j meet
  have act:(P j).eval 0=y*(Q j).eval 0:=by
   unfold y
   rw[eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
   rw[div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
  have u:=pay j act
  rw[ea,form_Cmul51,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at u
  apply dvd_trans _ u
  apply pow_dvd_pow
  have:=eq j
  dsimp only
  omega
 have zf:=st.hue51 (c:=3) pos trial cl (fun _=>rfl)
   (etaFlex60 e) (11/10) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num) (.inr miss)
 rw[rd,Nat.cast_add]
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*zFlex60 e by rw[mul_assoc,d]]
 rw[show 6*(zFlex60 e/(Fintype.card I:ℝ))*(11/10)*(Fintype.card I:ℝ)=33/5*zFlex60 e by
   rw[mul_right_comm _ (11/10),mul_assoc 6,d];ring] at zf
 interval_cases e<;>norm_num[zFlex60,etaFlex60] at zf ⊢<;>linarith only[zf]
variable {w d:ℕ} {z:ℝ}
theorem paintThree60 {x:L}
  (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (he:13≤ e)
  (trial:Trial H 4 P Q p w) (ww:w+d=3)
  (paint:Paint P Q p H x d) (hz:z=zFlex60 e) (top:e≤15)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i)):
  scope60 h B e P Q a p 0≤tag60 e:=by
 obtain ⟨v',eq,_⟩:=v.reduce fac
 have he':(13:ℝ)≤ e:=by exact_mod_cast he
 apply le_trans _ (show 14-(e:ℝ)≤tag60 e from le_max_left _ _)
 rcases paint.classes v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
 ·obtain rfl: w=2:=by omega
  exact fifthQuote60 v fac pr fixed unit he top trial u.some fd fp pay
 ·obtain rfl: w=2:=by omega
  exact twoQuote60 v fac pr fixed unit he top trial u s
 ·refine (hueScope60 (c:=7) v fac pr fixed unit lo (by omega) trial u _ (22/5) z hz rfl
    (by unfold etaFlex60;split<;>norm_num) (Or.inr fun i h=>by rw[s] at h;omega)).trans ?_
  rcases show d=2∨d=3 by omega with rfl|rfl<;>subst z
  all_goals first
   | rw[show w=1 by omega];interval_cases e<;>norm_num[zFlex60,etaFlex60]
   | rw[show w=0 by omega];interval_cases e<;>norm_num[zFlex60,etaFlex60]
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
theorem thin60 [Infinite L] [Fintype I] [Nonempty I] (r:Repair h B e P Q a p 4 (2*g) 0 0)
 (lo:13≤e) (he:e≤15) (le:g≤1) (fan:fan54 P Q p 5):
 scope60 h B e P Q a p g≤22:=by
 have cap (i:I):3*a i+2*g+0*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have v:=r.tariff54 cap pm fan (.inr (.inl rfl)) (W:=4) (.inl (by norm_num))
   (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (zFlex60 e) n
 unfold scope60
 rcases show g=0∨g=1 by omega with rfl|rfl
 ·interval_cases e<;>norm_num[zFlex60,etaFlex60,recovery60] at v ⊢<;>linarith only[v]
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*zFlex60 e by
   rw[←mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>norm_num[zFlex60,etaFlex60,recovery60] at v ⊢<;>linarith only[v]
namespace Bench
variable (v:Bench h B e P Q a p x g)
include v
theorem four60 [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15) (vg:0<d→0<g)
  (pr:g=0→ h.map (evalRingHom 0)≠0)
  (fac:h=C (X^d)*H)
  (src:∃T:L[X],T.eval 0=x∧¬X^5∣H.eval T)
  (pay:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0):
  ∀deep peak:Prop,(d=0→fan54 P Q p 5)→scope60 h B e P Q a p g≤ debt60 e d deep peak:=by
 intro deep peak fan
 obtain ⟨T,eq,no⟩:=src
 have tr:Trial h 4 P Q p (4+d):=by
  apply makeTrial v.hd v.hit
  refine ⟨T,eq,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+d+1=d+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 by_cases hg:1< g∨0< d
 ·have hi:14≤debt60 e d deep peak:=by
   have n:=Nat.cast_nonneg (α:=ℝ) d
   unfold debt60
   split_ifs<;>first | norm_num;done
                        | linarith only[show (2:ℝ)≤d by exact_mod_cast (by omega:2≤d)]
  exact thick60 (v.repair pr tr (fun _=>rfl) (fun _=>pay hg)) (by omega) v.room he
   (by linarith only[hi]) (.inr (.inr hi))
 have z0:d=0:=by omega
 subst d
 rw[show debt60 e 0 deep peak=22 by simp[debt60]]
 exact thin60 (v.repair pr tr (fun _=>rfl) (by omega)) v.room he (by omega) (fan rfl)
theorem settle60 [Infinite L] [Fintype I] [Nonempty I]
  (he:e≤15)
  (fac:h=C (X^d)*H)
  (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d→ Nonempty (Paint P Q p H x d))
  {f:L[X][X]} (fd:f.natDegree≤5) (fp:0<d→f.map (evalRingHom 0)≠0)
  (fpay:0<d→∀i,X^(a i)∣form f 5 (P i) (Q i))
  (alt:0< d→ g=0→ quotaV h B e P Q a)
  (top:1< g∨0< d→ PatchFee h B e P Q a x (2*g) 1 0)
  {A₄ A₂ A₀:L[X]} (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (fan:X^2∣A₂∧X^4∣h.eval (C x)→d=0→fan54 P Q p 5)
  (reg:(X^2∣A₂→¬X^4∣h.eval (C x))→
    let u:ℕ:=if 2*g=0 then 1 else 0
    PatchFee h B e P Q a x (2*g) (u+1) u)
  (peak:Prop) (pk:peak→d≤1)
  (test:¬peak→Trial f 5 P Q p 4∨Trial h 4 P Q p 4)
  (payh:∀i,X^(a i)∣form h 4 (P i) (Q i)):
  scope60 h B e P Q a p g≤
   (if 0< d then tag60 e else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
     debt60 e d (X^(d+2)∣A₂∧X^(d+4)∣h.eval (C x)) peak else 0):=by
 have nn:0≤(if 0< d then tag60 e else 0):=by split;exact tag60nn he;exact le_rfl
 obtain ⟨red,eq,rc⟩:=v.toWall.reduce fac
 by_cases iv:0< d∧g=0
 ·rcases iv with ⟨lo,rfl⟩
  rw[if_pos lo]
  split_ifs with m
  ·let deep:Prop:=X^(d+2)∣A₂∧X^(d+4)∣h.eval (C x)
   have app:=paintFour60 (f:=f) (w:=4) (p:=p) (z:=zFlex60 e) (x:=x) v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
   have hs:=split51 src fac
   by_cases dd:deep
   ·exact app (makeTrial red.hd v.hit (slope4 hs pr x)) (.inl rfl) (fun _ _=>dd) (paint lo).some rfl fd (fp lo) (fpay lo) peak pk test payh
   have no:X^2∣H.coeff 2→¬X^4∣H.eval (C x):=by
    intro y z
    apply dd
    constructor
    ·have eq:X^d*H.coeff 2=A₂:=by
      rw[←coeff_C_mul,←fac,src]
      simp[coeff_C_mul,coeff_X_pow]
     rw[pow_add,←eq]
     exact mul_dvd_mul dvd_rfl y
    rw[pow_add,fac,eval_mul,eval_C]
    exact mul_dvd_mul dvd_rfl z
   exact paintFour60 v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room he deep
    (makeTrial red.hd v.hit (slope3 hs no)) (.inr rfl) (by omega) (paint lo).some rfl fd (fp lo) (fpay lo) peak pk test payh
  rw[add_zero]
  obtain ⟨T,eq,no⟩:=slope3 (x:=x) src (fun l h=>m ⟨l,h⟩)
  rw[fac,eval_mul,eval_C] at no
  have le:d≤3:=by
   by_contra! h
   exact no (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  refine paintThree60 v.toWall fac pr (alt lo rfl) (fun i=>((paint lo).some.pt i).2.1) lo v.room
    (makeTrial (w:=3-d) red.hd v.hit ⟨T,eq,?_⟩) (by omega) (paint lo).some rfl he fd (fp lo) (fpay lo)
  rwa [show (4:ℕ)=d+(3-d+1) by omega,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at no
 have p0:g=0→ h.map (evalRingHom 0)≠0:=by
   intro e
   simpa only [fac,show d=0 by omega,pow_zero,map_one,one_mul] using pr
 by_cases m:X^2∣A₂∧X^4∣h.eval (C x)
 ·rw[if_pos m]
  exact (v.four60 he (by omega) p0 fac (slope4 (split51 src fac) pr x) top _ peak (fan m)).trans
   (le_add_of_nonneg_left nn)
 rw[if_neg m,add_zero]
 have h3:X^2∣A₂→¬X^4∣h.eval (C x):=fun l h=>m ⟨l,h⟩
 refine le_trans (regular60 (v.repair (u:=if 2*g=0 then 1 else 0)
  (c:=(if 2*g=0 then 1 else 0)+1) p0 (makeTrial v.hd v.hit (slope3 src h3))
  ?_ (fun _=>reg h3)) ?_ v.room he) nn
 all_goals split_ifs<;>intros<;>omega
end Bench
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.quote60 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:Bench h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (Paint P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (b0:X∣A₂) (h0:X∣h.eval (C x))
  (fd:f.natDegree≤5) (fp:0<d₀→f.map (evalRingHom 0)≠0) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (peak:Prop) (ord:¬peak→¬B6407Prefix.OrdinaryOrder (f.comp (C (C x)+X)) 5 ∨
    ¬B6407Prefix.OrdinaryOrder (h.comp (C (C x)+X)) 5) (pk:peak→d₀≤1):
  scope60 h B e P Q a p g≤
   (if 0< d₀ then tag60 e else 0)+(if X^2∣A₂∧X^4∣h.eval (C x) then
      debt60 e d₀ (X^(d₀+2)∣A₂∧X^(d₀+4)∣h.eval (C x)) peak else 0):=by
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)
 have div(l:0< d₀):C X∣h:=by
  rw[fac,map_pow]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
 have test (np:¬peak):Trial f 5 P Q p 4∨Trial h 4 P Q p 4:=
  (ord np).imp (Inputs.testTrial63 fd v.hit) (Inputs.testTrial63 v.hd.le v.hit)
 refine v.settle60 he fac pr paint fd fp ?_ ?_ ?_ src ?_ ?_ peak pk test kh
 ·intro hd i
  have qe:=((paint hd).some.pt i).2.1
  have yf:high 0 (y i):=divreg qe (by rw[ye i];exact high.basic _)
  apply formPay (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=valForm (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (regular12 N yf).1
  exact pp
 ·intro l zero α
  obtain ⟨A,_,deg,pay⟩:=verticalFix N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (div l) rk kh
  exact ⟨A,deg,by simpa only [zero,mul_zero,add_zero] using pay⟩
 ·intro h
  simp only[PatchFee,pow_zero,map_one,one_mul]
  by_cases l:0< d₀
  ·exact verticalFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
    y ye slo recov (div l) rk kh
  exact thickFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov (by omega) rk kh
 ·intro m h0
  have ph:h.map (evalRingHom 0)≠0:=by simpa only [fac,h0,pow_zero,map_one,one_mul] using pr
  exact slopeFan54 N src m.1 m.2 ph fd v.hd.le v.pq ye slo v.hit
 ·intro m
  exact regularFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov src b0 h0 m rk kh (by omega)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
set_option maxHeartbeats 1800000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
theorem fanMass60 {I:Type} [Fintype I] {D:I→I→ℝ} {p:I→ℕ} {r:I→ℝ} {A:ℝ}
 (dn:∀i j,0≤D i j) (pp:∀i,p i=0∨p i=1) (rn:∀i,0≤r i)
 (hb:∀i,p i=1→potential D r i≤A) (ap:0<A)
 (cov:∀η:ℝ,∀u:I→ℝ,0≤η^2*(5/6)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i≤5/6*A:=by
 let w:=fun i=>r i*p i
 have nn (i:I):0≤w i:=mul_nonneg (rn _) (by positivity)
 have sm (i:I):w i≤r i:=by
  rcases pp i with h|h<;>simp[w,h,rn]
 have est:(∑i,w i*(∑j,D i j*w j))≤(∑i,w i)*A:=by
  rw[Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases pp i with h|h
  ·simp[w,h]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (sm j) (dn i j))).trans (hb i h)) (nn i)
 have id:(∑i,w i*p i)=∑i,w i:=by
  apply Finset.sum_congr rfl
  intro i _
  rcases pp i with h|h<;>simp[w,h]
 have b:=cov (-A) w
 rw[id] at b
 change ∑i,w i≤_
 apply le_of_mul_le_mul_left _ ap
 linarith only[b,est]
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem fanPos60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 5) (bd:∀i,p i=1→a i≤4) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*(4+V/3))
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_ + ∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0≤(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  (add_nonneg h.nn vn) ex (v.chargeRoot m pos h r rp mr)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov0:=cover54 trial v.pq pm sh (.inr (.inl rfl))
 norm_num at cov0
 have cov:=cov0 η
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤5/6*(4+(V:ℝ)/3):=by
  rw[eq] at cov0
  exact fanMass60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(Point.paths m).nn _ _) pp ln (by
     intro i hp
     exact (lv i).le.trans (add_le_add_left (by exact_mod_cast bd i hp) _)) (by positivity) cov0
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ db ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
end Inputs
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem tariff60 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i≤ M i) (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p 5) (bd:∀i,p i=1→a i≤4) (pos:∀i,0<M i)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(5/6)+((c:ℝ)-6*η)*(5/6*(4+V/3))
  ≤ ((resultant h B 4 e).rootMultiplicity 0:ℝ)+4*u+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 have v:=r.inputs cap
 have fr (hv:0< V):(C (X^u)*B).map (evalRingHom 0)≠0 ∧
   Seal h (C (X^u)*B) 4 e P Q a (demand a p V c):=by
  obtain ⟨eq,bn⟩:=r.extra hv
  refine ⟨by simpa [eq] using bn,?_⟩
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have pay:=v.fanPos60 pos pm sh bd r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,←pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[ct] at pay
 push_cast at pay
 exact pay
end Repair
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}
theorem discount60 [Infinite L] [Fintype I] [Nonempty I] (r:Repair h B e P Q a p 4 (2*g) 0 0)
 (bd:∀i,p i=1→a i≤4) (lo:13≤e) (he:e≤15) (le:g≤1) (fan:fan54 P Q p 5):
 scope60 h B e P Q a p g≤5:=by
 have cap (i:I):3*a i+2*g+0*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have pm (i:I):2*p i≤capW a p g 1 i:=by unfold capW capV;omega
 have v:=r.tariff60 cap pm fan bd (by intro i;unfold capW;omega)
   (etaFlex60 e) (zFlex60 e/Fintype.card I) (by unfold etaFlex60;split<;>norm_num)
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have k:=div_mul_cancel₀ (zFlex60 e) n
 unfold scope60
 rcases show g=0∨g=1 by omega with rfl|rfl
 ·interval_cases e<;>norm_num[zFlex60,etaFlex60,recovery60] at v ⊢<;>linarith only[v]
 rw[mul_add,show 6*(zFlex60 e/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*(((2*1:ℕ):ℝ)/3))=4*zFlex60 e by
   rw[←mul_assoc,mul_assoc 6,k];norm_num;ring] at v
 interval_cases e<;>norm_num[zFlex60,etaFlex60,recovery60] at v ⊢<;>linarith only[v]
