import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.UnitRate72
import ProximityPrize.SubmissionBinaryLower.GapSignal63
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.FlexMount60
import ProximityPrize.SubmissionBinaryLower.BlendRecover60
import ProximityPrize.SubmissionBinaryLower.FieldGate60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]} {a p k M:I->ℕ} {w V c:ℕ}
theorem uATY78 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i<= M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)
  (η:ℝ) (le:(c:ℝ)<=6*η):
  ∃R T H U:ℝ,0<=R/\0<=T/\0<=H/\0<=U/\H<=R/\H<=w/\U<=T/\U<=1 /\
   (∀f:L[X][X],f.natDegree<=5 -> (∀i,X^(a i+1)∣form f 5 (P i) (Q i)) ->
    (Trial f 5 P Q p 4 \/Trial g d P Q p 3) -> H+U<=4) /\
   3*R+V*T+c*U<=e /\
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j<=
     3*η^2+(6*η-c)*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<= R:=by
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
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).uARc (v.tag m pos) hβ
 have pu (i:I):(p i:ℝ)<=1:=by
  rcases trial with q|⟨T,_,_,q⟩
  .simp[q]
  rw[q];split <;>norm_num
 have bd (s:I->ℝ) (sn:∀i,0<=s i):∑i,s i*p i<=∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i<=(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i<=(1:ℝ):=by
  rcases trial with q|⟨T,_,_,eq⟩
  .simp[q]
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
  have one:(1:ℝ)<=(M i:ℝ):=by exact_mod_cast pos i
  rw[Nat.cast_one]
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,one,?_⟩
  change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
  rw[<-map_mul,<-map_mul,<-map_sub]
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
  bd l ln,lh,bd t tn,th,?_,?_⟩
 .intro f fd pay alt
  rcases alt with tf|tg
  .let y:=v.tag m pos
   let z:I->ℝ:=fun i=>l i+t i
   have ww (i:I):0<=z i:=add_nonneg (ln i) (tn i)
   have cash (i:I):a i+1<=M i:=by have:=v.cap i;have:=pos i;omega
   have wv (i:I):(Point.paths m).run y z (y i)=((a i+1:ℕ):ℝ):=by
    rw[Nat.cast_add,Nat.cast_one,<-lv i,<-tv i]
    simp only[Paths.run,z,y,mul_add,Finset.sum_add_distrib]
   have bound:=v.uAmm m pos rp mr fd pay tf cash ww wv
   simpa only[z,add_mul,Finset.sum_add_distrib,Nat.cast_ofNat] using bound
  have b3:∑i,l i*p i<=(3:ℝ):=by
   simpa using tg.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
  linarith only[th,b3]
 apply uAvH (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V)
  (fun _ _=>Point.sym _ _) lv tv _ _ le cov
 .apply le_trans _ (lc.trans _)
  .apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
 .rw[Fintype.card_fin] at tc
  apply le_trans _ tc
  apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
end Inputs
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end


section
set_option maxHeartbeats 650000
set_option maxRecDepth 2800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
-- surcharge70 applies only to the unmarked-site estimate.
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem remote78 [Fintype I] [Infinite L] (pos:0< Fintype.card I)
  (he:e=13) (tt:t=0) (z:ℝ) (ze:z=ueJ e) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (aux:0<c→∃f:L[X][X],f.natDegree≤5∧f.map (evalRingHom 0)≠0∧
    ∀i,X^(rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i)))∣form f 5 (P i) (Q i))
  (qu:∀i,(Q i).eval 0≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
 ≤16*(c:ℝ):=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  by_cases strong:0<c∧v=0
  ·obtain ⟨cp,rfl⟩:=strong
   obtain ⟨f,fd,fp,pay⟩:=aux cp
   have nz:h≠0:=by intro e0;rw[e0,Polynomial.map_zero] at hn;contradiction
   rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) nz,natDegree_C,zero_add] at hd
   obtain ⟨nr,rc⟩:=costs rn 0
   rw[show (C (X^(0:ℕ)):L[X][X])=1 by simp,one_mul] at nr rc
   rw[zero_mul,add_zero] at rc
   have vi:Inputs h B 4 e P Q b (fun i=>b i+(3*c+0)) M:=by
    refine ⟨hd.le,nz,bd,nr,.inl hn,qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun _=>rfl,?_,?_⟩
    ·intro i
     change 2*b i+(b i+(3*c+0))≤ M i
     unfold M capV;rw[eq];omega
    intro i
    refine ⟨B,bd,by simp,fun _=>rfl,?_⟩
    intro j _
    have z:=raw j
    rw[tt,mul_zero,pow_zero,one_mul] at z
    apply dvd_trans _ z
    apply pow_dvd_pow
    change 2*b j+(b j+(3*c+0))≤3*a j+2*0
    rw[eq];omega
   let y:=fun i=>(P i).eval 0/(Q i).eval 0
   let S:=Finset.univ.image y
   obtain ⟨x,hx⟩:=Infinite.exists_notMem_finset S
   have cl:Cluster P Q (fun _=>0) S.card:=by
    refine ⟨y,insert x S,x,by simp,Finset.card_insert_le _ _,fun i=>Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),?_,?_⟩
    ·intro i
     exact (if_neg (show y i≠x by rintro rfl;exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
    intro i j
    rw[eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
    exact div_eq_div_iff (qu i) (qu j)
   obtain ⟨R,T,H,U,_,_,_,_,_,vol,_,_,bill⟩:=vi.uAux (w:=0) (D:=c) (extra:=0)
    (fun i=>by unfold M capV;rw[eq];omega) (fun _=>Nat.zero_le _) (.inl (fun _=>rfl))
    (fun _=>rfl) fd fp (fun i=>by rw[←eq];exact pay i) cl 0 (by norm_num)
   specialize bill (z/n) c
   have np:0<n:=by unfold n;exact_mod_cast pos
   have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,n]
   change _≤_ at bill
   rw[show (Fintype.card I:ℝ)=n from rfl,div_mul_cancel₀ z np.ne'] at bill
   have tt':6*(z/n)*(∑i,(a i:ℝ))=6*(z/n)*(∑i,(b i:ℝ))+6*z*c:=by rw[te];field_simp
   rw[tt']
   subst e z
   have rp:(rootMultiplicity 0 (resultant h B 4 13):ℝ)+c*13=
    rootMultiplicity 0 (resultant (C (X^c)*h) B 4 13):=by exact_mod_cast rc
   norm_num [ueJ,uhc] at bill ⊢
   linarith only[bill,rp,mul_le_mul_of_nonneg_right vol (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) c]
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=primitiveFactor bn
  have sp:v=0∨r=0:=by
   by_cases hv:v=0
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree≤e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have net:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:Repair h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro pos
    rw[show k=0 by unfold V at pos;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,formC G e (P i) (Q i) (X^r),←mul_assoc,←pow_add] at g
   rw[formC]
   have cancel:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left cancel).mp
   rw[←pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[eq];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,←pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs rn0 k).2;omega)
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
  have h:6*(z/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*(z/n)*(∑i,(a i:ℝ))-6*z*c+2*z*V:=by rw[te];field_simp;ring
  rw[h] at q
  have sv:v=0→c=0:=by omega
  subst e t z
  norm_num [ueJ,uhc] at q cost sum ⊢
  rcases sp with sp|sp
  ·have av:(v:ℝ)=0:=by exact_mod_cast sp
   have ac:(c:ℝ)=0:=by rw[sv sp,Nat.cast_zero]
   linarith only[av,ac,q,cost,sum,Nat.cast_nonneg (α:=ℝ) V]
  have ar:(r:ℝ)=0:=by exact_mod_cast sp
  linarith only[ar,q,cost,sum,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v,Nat.cast_nonneg (α:=ℝ) k]
end
end Outside
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem remote78 [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=ueJ e)
  (he:e=13) (x:Option L) (T:L[X]) (tt:tord T x=0)
  (aux:∀c:ℕ,0<c→(C (X^c):L[X][X])∣chart w H h x→
   ∃f:L[X][X],f.natDegree≤5∧f.map (evalRingHom 0)≠0∧
     ∀i,X^(valueG w H 4 h P Q x i)∣form f 5 (up w P Q x i) (dn Q x i))
  (qu:∀i,(dn Q x i).eval 0≠0)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+uhc e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    ≤16*(c:ℝ):=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  have aux1:=fun cp=>aux c cp ⟨u,v⟩
  unfold valueG at raw aux1
  rw[v] at fn raw aux1
  unfold metric valueG varRes
  rw[pe,v]
  exact Outside.remote78 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos he tt z ze hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn aux1 qu raw
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end


namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
noncomputable def unitBudget76 (t n m v b u z i a J τ hG:ℝ):ℝ:=
 31*u+68*i-(2121/20)*z+14*hG-(7071/100)*b+
  (17/3)*(7*t-2097166+8*(n+m)-11*v-(12*b+7*u+18*z+18*i+2*a+5*hG)-5*J)+
  28*v+69*m-62*J
noncomputable def unitBudget13 (t n m v b u z i a J τ tags hG:ℝ):ℝ:=
  18*u+68*i+17*a-(94/5)*z+(17)*hG-(269/10)*b+
  (17/3)*(7*t-2097166+8*(n+m)-11*v-(12*b+7*u+18*z+18*i+2*a+5*hG)-5*J)+
  26*v+(2721/100)*m-(2721/100)*J+tags+n+z-τ

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2

section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ} {x:L}

variable {H f:L[X][X]} [Fintype I] [Infinite L] [Nonempty I]
theorem many77 {d w b:ℕ} (dp:3≤d) (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0)
  (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p w) (cl:Cluster P Q p b)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0)
  (pay:∀i,X^(a i)∣form f 5 (P i) (Q i))
  (eq14:e=14):
  umF h B e P Q a p 0≤17*(d:ℝ):=by
 subst e
 have hp:0<d:=by omega
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have zf:=(hueWall (p:=p) (c:=3*d+1) v fac pr fixed unit hp (by omega)).uAux (D:=d) (extra:=1)
  pos pm trial (fun _=>rfl) fd fp (fun i=>dvd_trans (pow_dvd_pow _ (show shade a d i+d≤a i by have:=eq i;omega)) (pay i))
  cl (ue3 14) (by unfold ue3;split_ifs<;>norm_num)
 obtain ⟨R,T,A,U,hu,hz,_,ar,tu,hr,rn,sharp,paid⟩:=zf
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,zero_mul,add_zero]
 have dz:=div_mul_cancel₀ (ueJ 14) n
 rw[mul_add,show 6*(ueJ 14/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*d)=6*ueJ 14*d by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 rcases show d=3∨d=4∨5≤d by omega with rfl|rfl|big
 ·have h:=paid (ueJ 14/Fintype.card I) (92/25)
  rw[dz] at h
  norm_num[ueJ,ue3] at h hr ⊢
  linarith only[h,ar,hr,tu,hz,rn]
 ·have h:=paid (ueJ 14/Fintype.card I) (117/25)
  rw[dz] at h
  norm_num[ueJ,ue3] at h hr ⊢
  linarith only[h,ar,hr,tu,hz,rn]
 have h:=paid (ueJ 14/Fintype.card I) d
 rw[dz] at h
 have dn:(0:ℝ)≤d:=by positivity
 have dr:=mul_le_mul_of_nonneg_left hr dn
 have dt:=mul_le_mul_of_nonneg_left tu dn
 have dm:(5:ℝ)≤d:=by exact_mod_cast big
 norm_num[ueJ,ue3] at h ⊢
 linarith only[h,ar,hr,dr,dt,dm,rn]

theorem two77 (v:Wall h B e P Q a)
  (fac:h=C (X^2)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14):
  umF h B e P Q a p 0≤34:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 2 i:ℝ)+2):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have dz:=div_mul_cancel₀ (ueJ 14) n
 have bound0:Seal H B 4 14 P Q (shade a 2) (fun i=>shade a 2 i+7):=by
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

 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,vol,paid⟩:=
   (hueWall (p:=p) (c:=7) v fac pr fixed unit (by decide) le_rfl).uATY
    (V:=7) (c:=0) pos pm trial (fun _=>by simp) ⟨bn,bound0⟩
    (ue3 14) (by norm_num[ue3])
 have zf:=paid (ueJ 14/Fintype.card I) (251/75)
 rw[mul_add,show 6*(ueJ 14/(Fintype.card I:ℝ))*((Fintype.card I:ℝ)*2)=6*ueJ 14*2 by rw[←mul_assoc,mul_assoc 6 _ _,dz]]
 norm_num[ueJ,ue3] at zf hu vol ⊢
 linarith only[zf,ar,hz,ut,vol]

theorem uCnn (v:Wall h B e P Q a)
  (fac:h=C (X^1)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a) (unit:∀i,(Q i).eval 0≠0) (lo:13≤e) (he:e≤15)
  (trial:Trial H 4 P Q p 4) (bn:B.map (evalRingHom 0)≠0) (e14:e=14)
  (price:ℝ) (admissible:18≤price ∨ (17≤price ∧ ∃f:L[X][X],f.natDegree≤5 ∧
   (∀i,X^(a i)∣form f 5 (P i) (Q i)) ∧ (Trial f 5 P Q p 4 ∨ Trial H 4 P Q p 3))):
  umF h B e P Q a p 0≤price:=by
 subst e
 obtain ⟨v',eq,rc⟩:=v.reduce fac
 have pos (i:I):0<capW a p 0 1 i:=by unfold capW;omega
 have pm (i:I):p i≤capW a p 0 1 i:=by unfold capW capV;omega
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a 1 i:ℝ)+1):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 unfold umF
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,mul_zero,mul_one,one_mul]
 have d:=div_mul_cancel₀ (ueJ 14) n
 have bound0:Seal H B 4 14 P Q (shade a 1) (fun i=>shade a 1 i+4):=by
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

 obtain ⟨R,T,Ht,U,_,tn,_,un,ar,hu,ut,hz,sharp,vol,paid⟩:=
   (hueWall (p:=p) (c:=4) v fac pr fixed unit (by decide) le_rfl).uATY78
    (V:=4) (c:=0) pos pm trial (fun _=>by simp) ⟨bn,bound0⟩
    (ue3 14) (by norm_num[ue3])
 have zf:=paid (ueJ 14/Fintype.card I) (176/75)
 rw[mul_add,show 6*(ueJ 14/(Fintype.card I:ℝ))*(Fintype.card I:ℝ)=6*ueJ 14 by rw[mul_assoc,d]]
 norm_num[ueJ,ue3] at zf hu vol ⊢
 rcases admissible with high|⟨high,f,fd,pay,tr⟩
 ·linarith only[zf,ar,hz,ut,vol,high]
 have kk:=sharp f fd (by intro i;rw[←eq i];exact pay i) tr
 linarith only[zf,ar,hz,ut,vol,high,kk]

end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ubi FifthJet uco uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
include N in
theorem Bench.many77 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:Bench h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (Paint P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (bn:d₀=2→B.map (evalRingHom 0)≠0) (hd:2≤d₀) (e14:e=14)
  (fd:f.natDegree≤5) (fp:f.map (evalRingHom 0)≠0) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i))):
  umF h B e P Q a p g≤17*(d₀:ℝ):=by
 have lo:0<d₀:=by omega
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)

 have dv:C X∣h:=by rw[fac,map_pow];exact dvd_mul_of_dvd_left (dvd_pow_self _ lo.ne') _
 have hs:=slope4 (uAXR src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  have fixed:quotaV h B e P Q a:=by
   intro α
   obtain ⟨A,_,deg,pay⟩:=verticalFix N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
    y ye slo recov dv rk kh
   exact ⟨A,deg,by simpa only [mul_zero,add_zero] using pay⟩
  have unit:=fun i=>((paint lo).some.pt i).2.1
  rcases eq_or_lt_of_le hd with h2|h3
  ·subst d₀
   norm_num
   exact two77 v.toWall fac pr fixed unit v.room he (makeTrial red.hd v.hit hs) (bn rfl) e14
  obtain ⟨_,⟨cl⟩,_⟩:=((paint lo).some.classes red).resolve_left (by intro h;omega)
  refine _root_.ProximityPrize.SubmissionBinaryLower.ucH.Push.many77 (f:=f) (by omega) v.toWall fac pr fixed unit v.room he (makeTrial red.hd v.hit hs) cl fd fp ?_ e14
  intro i
  have qe:=unit i
  have yf:high 0 (y i):=divreg qe (by rw[ye i];exact high.basic _)
  apply formPay (v.qn i) (ye i) fd
  rw[slo i]
  have paid:=valForm (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
  have pp:=paid.mul (usU N yf).1
  exact pp
 obtain ⟨T,te,no⟩:=hs
 have tr:Trial h 4 P Q p (4+d₀):=by
  apply makeTrial v.hd v.hit
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+d₀+1=d₀+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 have pos:(2:ℝ)≤d₀:=by exact_mod_cast hd
 refine uAXm (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.room he (by positivity) (.inr (.inr (by linarith only[pos])))
 intro _
 simp only[PatchFee,pow_zero,map_one,one_mul]
 exact verticalFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq y ye slo recov dv rk kh

include N in
theorem Bench.peak71 [Infinite L] {I:Type} [Fintype I] [Nonempty I]
  {h H f B:L[X][X]} {e d₀ g:ℕ} {P Q:I→ L[X]}
  {a p:I→ℕ} {x:L} (v:Bench h B e P Q a p x g)
  (he:e≤15)
  (fac:h=C (X^d₀)*H) (pr:H.map (evalRingHom 0)≠0)
  (paint:0< d₀→ Nonempty (Paint P Q p H x d₀))
  {A₄ A₂ A₀ r:L[X]}
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (bn:B.map (evalRingHom 0)≠0) (eq:d₀=1) (e14:e=14)
  (fd:f.natDegree≤5) (rk:X^(2*g)∣r)
  (y:I→ FractionRing L[X]) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (recov:∀i,V(y i) B=φ r*(V(y i) h^3*d.d2 (y i)))
  (price:ℝ) (ord:18≤price ∨ (17≤price ∧ (¬ucD.OrdinaryOrder (f.comp (C (C x)+X)) 5 ∨
    ¬ucD.OrdinaryOrder (h.comp (C (C x)+X)) 5))):
  umF h B e P Q a p g≤price:=by
 have cheap:(14:ℝ)≤price:=by rcases ord with l|⟨l,_⟩<;>linarith
 subst d₀
 have kh(i:I):X^(a i)∣form h 4 (P i) (Q i):=by
  rw[v.eq];simpa using pow_rootMultiplicity_dvd (form h 4 (P i) (Q i)) (0:L)

 have dv:C X∣h:=by rw[fac,pow_one];exact dvd_mul_right _ _
 have hs:=slope4 (uAXR src fac) pr x
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·obtain ⟨red,_,_⟩:=v.toWall.reduce fac
  refine uCnn v.toWall fac pr ?_ (fun i=>((paint (by decide)).some.pt i).2.1)
   v.room he (makeTrial red.hd v.hit hs) bn e14 price ?_
  swap
  ·rcases ord with hh|⟨hh,test⟩
   ·exact .inl hh
   refine .inr ⟨hh,f,fd,?_,uCBS fd red.hd v.hit fac test⟩
   intro i
   have qe:=((paint (by decide)).some.pt i).2.1
   have yf:high 0 (y i):=divreg qe (by rw[ye i];exact high.basic _)
   apply formPay (v.qn i) (ye i) fd
   rw[slo i]
   have paid:=valForm (h:=h) (k:=a i) qe (v.qn i) (ye i) v.hd.le (kh i)
   have pp:=paid.mul (usU N yf).1
   exact pp
  intro α
  obtain ⟨A,_,deg,pay⟩:=verticalFix N α P Q a v.hd.le fd v.bd v.room v.qn v.pq
   y ye slo recov dv rk kh
  exact ⟨A,deg,by simpa only [mul_zero,add_zero] using pay⟩
 obtain ⟨T,te,no⟩:=hs
 have tr:Trial h 4 P Q p (4+1):=by
  apply makeTrial v.hd v.hit
  refine ⟨T,te,?_⟩
  rwa [fac,eval_mul,eval_C,show 4+1+1=1+5 by omega,pow_add,
     mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
 refine uAXm (v.repair (by omega) tr (fun _=>rfl) ?_) hg v.room he (by linarith) (.inr (.inr cheap))
 intro _
 simp only[PatchFee,pow_zero,map_one,one_mul]
 exact verticalFix N x P Q a v.hd.le fd v.bd v.room v.qn v.pq y ye slo recov dv rk kh
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open Twin (unit60)
variable {s:ubh D}
set_option maxHeartbeats 1700000
include NL in
private theorem uCnyPeakPrim76 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2≤ D.k j) (eq:t.tier.e=14) (big:3≤D.k j)
  (bn:(Push.chart W₀ t.tier.J A (some (point j))).map (evalRingHom 0)≠0):
  t.net68 (some (point j))≤18:=by
  apply (t.u7b _).trans
  let F:=Push.chart W₀ t.tier.J A (some (point j))
  change F.map (evalRingHom 0)≠0 at bn
  rw[t.uAlZ j hj]
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:=t.uAZz NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
  have p:=t.uBAm NL clear j hj fac
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.uAFl (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=uBPS (D:=D) (ix:=ix) j hj

  have ed:d≤1:=by
   rw[←uBAv t.ct j (by have:=t.cap j;omega)]
   exact (le_rootMultiplicity_iff D.ucc).mpr (uAXr j fac 2)
  rcases show d=0∨d=1 by omega with rfl|d1
  ·have z:=b.uBCa NL t.tier.high fac pr p (u5q j) b0 h0
    (natDegree_map_le.trans t.ct.fc) (by omega) rk y ye True (by simp) (by omega) sl recov
   refine z.trans ?_
   norm_num[eq,debt60]
   split<;>norm_num
  exact b.peak71 NL t.tier.high fac pr p (u5q j) bn d1 eq
    (natDegree_map_le.trans t.ct.fc) rk y ye sl recov 18 (.inl le_rfl)

include NL in
theorem uCny (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2≤ D.k j):
  t.net68 (some (point j))≤
   tag60 t.tier.e*(if j∈tags47 D then (1:ℝ) else 0)+
   unit60 t.tier.e*(((f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):ℝ)-
    11*(if 3≤ D.k j then 1 else 0))+
    (if t.tier.e=14 then 28 else 37)*(if 3≤ D.k j then 1 else 0):=by

  have one:=t.uBGJ NL clear f j hj
  by_cases eq:t.tier.e=14
  case neg=>simp only[if_neg eq] at one ⊢;exact (t.u7b _).trans one
  by_cases big:3≤D.k j
  case neg=>simp only[if_neg big,mul_zero] at one ⊢;exact (t.u7b _).trans one
  simp only[if_pos eq,if_pos big,mul_one] at one ⊢
  let F:=Push.chart W₀ t.tier.J A (some (point j))
  by_cases bn:F.map (evalRingHom 0)≠0
  case neg=>
   have n:F.coeff 14≠0:=by
    unfold F
    rw[coeChart]
    exact uni_ne (t.top68 eq) _ _
   have k:0<(F.coeff 14).rootMultiplicity 0:=by
    rw[rootMultiplicity_pos n]
    have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at h
    exact h
   have m:(1:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k
   have evenClass77:2≤(F.coeff 14).rootMultiplicity 0:=by
    obtain ⟨R,hr⟩:=t.square77 eq
    have sq:∃S:L[X],F.coeff 14=S^2:=by
     unfold F
     rw[coeChart,hr]
     exact ⟨shifted (point j) R,map_pow (shifted (point j)) R 2⟩
    obtain ⟨S,hS⟩:=sq
    rw[hS,pow_two] at n k ⊢
    rw[rootMultiplicity_mul n] at k ⊢
    omega
   have m2:(2:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast evenClass77
   rw[net68,urT,if_pos eq]
   unfold F at m2
   linarith only[one,m2]
  have hq:11≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=f.paid51 j 11
    ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ j,big⟩)) _).trans (uhr.peaks_both f))
  have lo:(11:ℝ)≤(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j):=by exact_mod_cast hq
  have pos:=mul_nonneg (u80 t.tier.high) (show 0≤(if j∈tags47 D then (1:ℝ) else 0) by split<;>norm_num)
  have nu:0≤unit60 t.tier.e:=by unfold unit60;split_ifs<;>norm_num
  exact ((t.uCnyPeakPrim76 NL clear f j hj eq big bn).trans (show (18:ℝ)≤28 by norm_num)).trans
    (le_add_of_nonneg_left (add_nonneg pos (mul_nonneg nu (sub_nonneg.mpr lo))))

private theorem uDib {f:BiPoly L} (x:L) (fd:f.natDegree≤5)
 (fp:f.map (evalRingHom 0)≠0) (fz:(f.coeff 5).eval 0=0):
 ¬OrdinaryOrder (f.comp (C (C x)+X)) 5:=by
 intro ht
 let F:=f.map (evalRingHom 0)
 have fl:F.natDegree<5:=by
  have le:F.natDegree≤5:=natDegree_map_le.trans fd
  apply lt_of_le_of_ne le
  intro a
  have c:=leadingCoeff_ne_zero.mpr fp
  rw[leadingCoeff,show (f.map (evalRingHom 0)).natDegree=5 from a,coeff_map,coe_evalRingHom] at c
  exact c fz
 have z:F.comp (C x+X)=0:=by
  ext j
  rw[coeff_zero]
  by_cases sm:j<5
  ·have h:=ht 0 j (by omega)
   rw[coeff_zero_eq_eval_zero,←coe_evalRingHom,←coeff_map,Polynomial.map_comp,Polynomial.map_add,
     map_C,map_X,coe_evalRingHom,eval_C] at h
   exact h
  apply coeff_eq_zero_of_natDegree_lt
  have deg:(C x+X).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ deg) (by rw[mul_one];omega)
 apply fp
 have h:=congrArg (fun p:L[X]=>p.comp (X-C x)) z
 simpa only [comp_assoc,add_comp,C_comp,X_comp,add_sub_cancel,add_sub_cancel_left,comp_X,zero_comp,
   show C x+(X-C x)=X by ring] using h
include NL in
private theorem uBGJSmall76 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2≤ D.k j)
  (small:utl D j∧(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)≤2):
  t.uk6 (some (point j))≤16/3:=by
  obtain ⟨m,one⟩:=small
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:=t.uAZz NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
  have dz:d=0:=by
   by_contra nz
   have hh:=f.uAiN j hj m ((dvd_pow_self _ nz).trans (uAXr j fac 2))
   omega
  subst d
  rw[pow_zero,map_one,one_mul] at fac
  rw[←fac] at pr
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.uAFl (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=(uBPU (D:=D) (ix:=ix) j).mpr m
  have q:=b.five60 NL t.tier.high pr (uCbQ (ix:=ix) f j hj m one) (u5q j)
    b0 h0 (natDegree_map_le.trans t.ct.fc) rk y ye sl recov
  rw [t.uAlZ j hj];exact q.trans (by norm_num)

include NL in
private theorem uCnyUnit76 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0)
  {s:ubh D} (f:Twin s) (j:I) (hj:2≤ D.k j) (eq:t.tier.e=14):
  let q:ℕ:=(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)
  t.net68 (some (point j))≤(17/3:ℝ)*((q:ℝ)-11*(if 3≤D.k j then 1 else 0))+
    28*(if 3≤D.k j then 1 else 0):=by
  intro q
  have ng:=t.u7b (some (point j))
  let F:=Push.chart W₀ t.tier.J A (some (point j))
  have rebate (bn:¬F.map (evalRingHom 0)≠0):
    t.net68 (some (point j))+9≤t.uk6 (some (point j)):=by
   have n:F.coeff 14≠0:=by
    unfold F
    rw[coeChart]
    exact uni_ne (t.top68 eq) _ _
   have k':0<(F.coeff 14).rootMultiplicity 0:=by
    rw[rootMultiplicity_pos n]
    have h:=congrArg (·.coeff 14) (not_ne_iff.mp bn)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at h
    exact h
   have m:(1:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast k'
   have even77:2≤(F.coeff 14).rootMultiplicity 0:=by
    obtain ⟨R,hr⟩:=t.square77 eq
    have sq:∃S:L[X],F.coeff 14=S^2:=by
     unfold F
     rw[coeChart,hr]
     exact ⟨shifted (point j) R,map_pow (shifted (point j)) R 2⟩
    obtain ⟨S,hS⟩:=sq
    rw[hS,pow_two] at n k' ⊢
    rw[rootMultiplicity_mul n] at k' ⊢
    omega
   have m2:(2:ℝ)≤(F.coeff 14).rootMultiplicity 0:=by exact_mod_cast even77
   rw[net68,urT,if_pos eq]
   unfold F at m2
   linarith only[m2]
  have nn:0≤(q:ℝ):=Nat.cast_nonneg _
  by_cases small:utl D j∧q≤2
  ·have fee:=t.uBGJSmall76 NL clear f j hj small
   have pk:¬3≤D.k j:=by
    intro pk
    have m:11≤q:=f.paid51 j 11
     ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.peaks_both f))
    omega
   have mn:1≤q:=by
    refine f.paid51 j 1 ?_
    rw[pow_one]
    by_cases os:j∈off s
    ·exact dvd_mul_of_dvd_left ((loc_factor _ _ os).trans (Twin.Cool.Link.Root.u1a.off_dvd f)) _
    have inc:j∈uASB s:=Finset.mem_filter.mpr
     ⟨Finset.mem_filter.mpr ⟨by
     by_contra nf
     exact os (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,nf⟩),hj⟩,by omega,small.1⟩
    exact (loc_factor _ _ inc).trans f.uAZy
   have mr:(1:ℝ)≤q:=by exact_mod_cast mn
   rw[if_neg pk]
   linarith only[fee,mr,ng]
  letI:Nonempty (↥t.labels):=Finset.card_pos.mp (lt_of_lt_of_le (by decide:0<70000000) t.n) |>.to_subtype
  let x:=some (point j)
  have b:=t.uAZz NL clear j hj
  obtain ⟨d,u,fac,pr⟩:=primitiveFactor b.hn
  have p:=t.uBAm NL clear j hj fac
  obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.uAFl (point j) (f:=D.f0.map μ) NL t.eq
  obtain ⟨b0,h0⟩:=uBPS (D:=D) (ix:=ix) j hj
  have fp:0<d→((D.f0.map μ).map (shifted (point j))).map (evalRingHom 0)≠0:=by
   intro hd
   have hp:(h₀).map (shifted (point j))=C (X^d)*u:=fac
   have flat (p:BiPoly L):residue (shiftBi (point j) 0 p)=(p.map (shifted (point j))).map (evalRingHom 0):=by
    rw[shiftBi,peelShift,C_0,C_0,zero_add,comp_X]
   have pr':=t.ct.prim (point j)
   rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
     zero_pow hd.ne',C_0,zero_mul] at pr'
   exact pr'.resolve_right (not_not.mpr rfl)
  have exactOrd:¬3≤D.k j→¬OrdinaryOrder (N47.sf D j) 5∨¬OrdinaryOrder (N47.sh D j) 5:=by
   intro no
   exact (t.ct.two j (by omega)).2.2.2.2
  unfold N47.sf N47.sh at exactOrd
  rw[shiftBi,shiftBi,peelShift] at exactOrd
  have third:d=3→¬OrdinaryOrder (((D.f0.map μ).map (shifted (point j))).comp (C (C (ι (D.y j)))+X)) 5:=by
   intro eq
   refine uDib (f:=(D.f0.map μ).map (shifted (point j))) _ (natDegree_map_le.trans t.ct.fc) (fp (by omega)) ?_
   have h:(X-C (BinaryIRSProfile.domain j))^2∣D.gj 2:=
    (pow_dvd_pow _ (by omega:2≤d)).trans (uAXr j fac 2)
   have dh:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 2).derivative:=by
    obtain ⟨A,eq⟩:=h
    rw[eq,derivative_mul,uc9,zero_mul,zero_add]
    exact dvd_mul_right _ _
   have h5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ulj D 2).symm
   rw[coeff_map,coeff_map,h5,←coeff_zero_eq_eval_zero]
   exact X_pow_dvd_iff.mp ((uxO j 2 _).mpr dh) _ (by decide)
  have fee:=b.uBCa NL t.tier.high fac pr p (u5q j) b0 h0 (natDegree_map_le.trans t.ct.fc) fp rk y ye (3≤D.k j) exactOrd third sl recov
  simp only[uBPU] at fee
  simp only[uAm0,uxO] at fee
  have fe:t.uk6 (some (point j))≤(if 0<d then tag60 t.tier.e else 0)+
    (if utl D j then debt60 t.tier.e d (3≤D.k j) (uAcr D j d) else 0):=by
   rw[t.uAlZ j hj]
   exact fee
  clear fee
  by_cases pk:3≤D.k j
  ·rw[if_pos pk]
   have m:11≤q:=f.paid51 j 11
    ((pow_dvd_pow_of_dvd (loc_factor j (uhr.peaks D) (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.peaks_both f))
   have mr:(11:ℝ)≤q:=by exact_mod_cast m
   by_cases bn:F.map (evalRingHom 0)≠0
   ·have xp:=t.uCnyPeakPrim76 NL clear f j hj eq pk bn
    linarith only[mr,xp]
   have one:d≤1:=by
    rw[←uBAv t.ct j (by have:=t.cap j;omega)]
    exact (le_rootMultiplicity_iff D.ucc).mpr (uAXr j fac 2)
   rcases show d=0∨d=1 by omega with rfl|rfl <;>
    norm_num[eq,pk,debt60,tag60] at fe ⊢ <;>split_ifs at fe <;>linarith only[fe,mr,rebate bn]
  rw[if_neg pk]
  norm_num only[mul_zero,sub_zero,add_zero]
  by_cases marks:utl D j
  case neg=>
   norm_num[eq,tag60,marks] at fe
   linarith only[fe,ng,nn]
  have three:3≤q:=by by_contra! lt;exact small ⟨marks,by omega⟩
  have qr:(3:ℝ)≤q:=by exact_mod_cast three
  have qd:3*d≤q:=f.m4Max75 j hj marks d (uAXr j fac)
  have qdr:3*(d:ℝ)≤q:=by exact_mod_cast qd
  rcases show d=0∨d=1∨2≤d by omega with rfl|rfl|hd
  ·norm_num[eq,tag60,marks,debt60] at fe
   linarith only[fe,ng,qr]
  ·by_cases bn:F.map (evalRingHom 0)≠0
   ·have xp:=b.peak71 NL t.tier.high fac pr p (u5q j) bn rfl eq
     (natDegree_map_le.trans t.ct.fc) rk y ye sl recov 17 (.inr ⟨le_rfl,exactOrd pk⟩)
    rw[←t.uAlZ j hj] at xp
    linarith only[ng,qr,xp]
   norm_num[eq,tag60,marks,debt60,pk] at fe
   linarith only[fe,qr,rebate bn]
  by_cases bn:d=2→F.map (evalRingHom 0)≠0
  ·have xp:=b.many77 NL t.tier.high fac pr p (u5q j) bn hd eq
    (natDegree_map_le.trans t.ct.fc) (fp (by omega)) rk y ye sl recov
   rw[←t.uAlZ j hj] at xp
   linarith only[ng,qdr,xp]
  push Not at bn
  obtain ⟨rfl,bn⟩:=bn
  norm_num[eq,tag60,marks,debt60,pk] at fe
  have six:(6:ℝ)≤q:=by exact_mod_cast (by omega:6≤q)
  split_ifs at fe <;>linarith only[fe,six,rebate (not_ne_iff.mpr bn)]

theorem uCWq:
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.net68 x)=
  ∑i∈ugY D,t.net68 (some (point i)):=by
  rw[Finset.sum_filter,ugi.on_grid t.inc _ (by simp[token])
   (fun x n=>by simp[token,off_marks D n]),←Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (point i))=1)=ugY D:=by
   ext i
   simp only[token,marks_eq,badge,ugY,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
theorem uCWv (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0) (f:Twin s):
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.net68 x)≤
  tag60 t.tier.e*((tags47 D).card:ℝ)+Twin.unit60 t.tier.e*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+(if t.tier.e=14 then 28 else 37)*D.n3:=by
  rw[t.uCWq]
  have b:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.uCny NL clear f i (Finset.mem_filter.mp hi).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,high_mass,←Nat.cast_sum] at b
  have p:=hit_mass (ugY D) (tags47 D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (u80 t.tier.high)) le_rfl) le_rfl)
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section UnitFlexFarSite60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 1100000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
open ugW
/-- Away from the anchor divisor the auxiliary factor does not vanish. -/
theorem u3y (ur:U∣r^98000) {x:L} (rx:(μ r).eval x≠0):ordK(x,U)=0:=by
  apply rootMultiplicity_eq_zero
  intro u
  have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
  rw[map_pow,eval_pow] at k
  exact pow_ne_zero _ rx k

/- The common pole yields simultaneous contact for all surviving labels.
Its extra numerator valuation comes from a single divisor of T. -/
include NL sd in
private theorem pole64Unit76
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:ordK(x,U)=0):
  t.net68 (some x)≤((if t.tier.e=14 then ((-2121/20):ℝ) else if t.tier.e=13 then (-94/5) else 3)*ordK(x,T)+(if t.tier.e=14 then (14:ℝ) else if t.tier.e=13 then 17 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))+(if t.tier.e=14 then (17/3:ℝ) else if t.tier.e=13 then 17/3 else unit60 t.tier.e)*ordK(x,m.q):=by
  have z:token D (some x)=0:=by have := token_le D (some x);omega
  have ml:marksLow D T x=0:=by
   by_cases ongrid:∃j:I,point j=x
   case neg=>exact u7v D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[u0n,badgeLow,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,marks_eq,badge,if_pos k]
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   exact ll.2 ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,ml,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.uBFw n rfl t.tier.low t.tier.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:=m.finite t.ct tp aux x hx div
  obtain ⟨G,dG,dgc,formT⟩:=sd.valT
  have gn:μ T≠0:=(Polynomial.map_ne_zero_iff (ι).injective).mpr t.tn
  have gd:rootMultiplicity x G≤ordK(x,T):=(le_rootMultiplicity_iff gn).mpr
    ((pow_rootMultiplicity_dvd G x).trans dG)
  have va (i:↥t.labels):valueG W₀ H₀ 4 h₀ t.P t.Q (some x) i=
    4*ordK(x,T)+rootMultiplicity x G:=by
   rw[valueG,up,dn,form_place _ t.frame.hc (t.frame.sheet.pd i),orderSome (t.frame.fn i)]
   obtain ⟨C₀,M,cp,cm,eq⟩:=formT i
   exact uBPw x tx cp cm (t.frame.fn i) eq
  let N:ℝ:=Fintype.card (↥t.labels)
  let a':=valueG W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=metric W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,T)+rootMultiplicity x G):=by
   simp only[a',va,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.labels):(ordK(x,T):ℝ)≤k i j:=by
   apply uA2m t.P t.Q _ W₀ x _ sd.detT
   intro l
   rw[capV,va l]
   omega
  have ke:N*N*ordK(x,T)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  by_cases he:t.tier.e=14
  ·obtain ⟨c',dv,rate⟩:=t.frame.uC8M n he (some x) (ordK(x,T)) (rootMultiplicity x G)
     (t.raw NL (some x)) p px va ke
   have ch':=m.finite t.ct tp aux x hx dv
   rw[ux,mul_zero,zero_add] at ch'
   let lead:=urT t.tier.e (chart W₀ t.tier.J A (some x))
   have alt:2317/500*min (10*(ordK(x,T):ℝ)+3*rootMultiplicity x G+2*varG W₀ t.tier.G a (some x)) (14*ordK(x,T))≤lead+121*((1/N)^2*(∑i,∑j,k i j)-ordK(x,T)):=by
    let μ₀:=ordK(x,T)
    let M:=capV (valueG W₀ H₀ 4 h₀ t.P t.Q (some x)) (p (some x)) (varG W₀ t.tier.G a (some x))
    let L₀:=min (10*μ₀+3*rootMultiplicity x G+2*varG W₀ t.tier.G a (some x)) (14*μ₀)
    have cap (i:↥t.labels):μ₀+L₀≤M i:=by unfold M capV L₀ μ₀ <;>rw[va] <;>omega
    have dv (i:↥t.labels):X^μ₀∣dn t.Q (some x) i:=by
     rw[dn,uni,uqU]
     exact (pow_rootMultiplicity_dvd (μ T) x).trans (sd.den71 i)
    have nu (i:↥t.labels):(up W₀ t.P t.Q (some x) i).eval 0≠0:=by
     refine (t.frame.sheet.local_pair (some x) i).resolve_right (not_not.mpr ?_)
     rw[dn,uni,taylor_eval,zero_add]
     exact eval_eq_zero_of_dvd_of_eval_eq_zero (sd.den71 i) tx
    have val (i:↥t.labels):X^L₀∣Push.form (chart W₀ t.tier.J A (some x)) 14
      (up W₀ t.P t.Q (some x) i) (dn t.Q (some x) i):=by
     have hw:=t.raw NL (some x) i
     rw[he,show tord (μ T) (some x)=μ₀ from rfl] at hw
     apply (mul_dvd_mul_iff_left (pow_ne_zero (2*μ₀) X_ne_zero)).mp
     rw[←pow_add]
     refine dvd_trans (pow_dvd_pow _ ?_) hw
     rw[va]
     unfold L₀ μ₀
     omega
    have nz:(chart W₀ t.tier.J A (some x)).coeff 14≠0:=by
     rw[Push.chart,coeff_map]
     exact uni_ne (t.top68 he) 0 (some x)
    have h:=uAQr.fourteen _ _ _ M μ₀ 14 L₀ (min_le_right _ _) n cap nu dv val kl nz
    have w:(ordK(x,T):ℝ)≤(1/N)^2*(∑i,∑j,k i j):=by
     have pn:0<N:=by unfold N;exact_mod_cast n
     field_simp
     linarith only[ke]
    unfold lead urT
    rw[if_pos he]
    change (L₀:ℝ)≤rootMultiplicity 0 ((chart W₀ t.tier.J A (some x)).coeff 14)+
      26*((1/N)^2*(∑i,∑j,k i j)-ordK(x,T)) at h
    unfold L₀ μ₀ at h
    push_cast at h
    linarith only[h,w]
   have bound:=rate (ordK(x,m.q)) (Nat.cast_nonneg _) (by exact_mod_cast ch') gd lead (uAF3 _ _) alt
   unfold lead at bound
   unfold net68 uk6
   simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,z,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[metric,px] at bound
   have drop (a b : ↥t.labels → ℕ) (u : ℕ) : capW a b u 0 = capV a b u := by
    funext i
    simp [capW]
   simp [he,unit60,drop] at bound ⊢
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg:rootMultiplicity x G≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg':(rootMultiplicity x G:ℝ)≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg
   simp only[coe_mapRingHom] at hg'
   linarith! only [bound,hg']
  refine (t.u7b _).trans ?_
  simp only[if_neg he,zero_mul,add_zero]
  have pay:=earn60 t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke fee
  have e:(if t.tier.e=13 then 1/50 else 31/2)*(c:ℝ)+(if t.tier.e=13 then 401/50 else 19)*tord (μ T) (some x)+
    (if t.tier.e=13 then 849/50 else if t.tier.e=14 then 14 else 12)*rootMultiplicity x G-
    (if t.tier.e=13 then 269/10 else 44)*ordK(x,T)≤(if t.tier.e=13 then (-94/5) else 3)*(ordK(x,T):ℝ)+(if t.tier.e=13 then 17 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0)))+ (if t.tier.e=13 then (17/3:ℝ) else unit60 t.tier.e)*ordK(x,m.q):=by
   rw[show tord (μ T) (some x)=ordK(x,T) from rfl]
   rw[ux,mul_zero,zero_add] at ch
   have hc:3*(c:ℝ)≤3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast ch
   have hg:(rootMultiplicity x G:ℝ)≤ordK(x,T):=by exact_mod_cast gd
   have cn:μ (EuclideanDomain.gcd T (D.gj 0))≠0:=
    Polynomial.map_ne_zero (ne_zero_of_dvd_ne_zero t.tn (EuclideanDomain.gcd_dvd_left T (D.gj 0)))
   have hg1:rootMultiplicity x G≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=
    (le_rootMultiplicity_iff cn).mpr ((pow_rootMultiplicity_dvd G x).trans dgc)
   have hg2:(rootMultiplicity x G:ℝ)≤ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by exact_mod_cast hg1
   unfold unit60
   split_ifs <;> linarith only[hc,hg,hg2,Nat.cast_nonneg (α:=ℝ) (ordK(x,T)),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  unfold uk6
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,z,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,metric,px] at pay
  exact pay.trans e

include NL sd in
theorem pole64
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (tx:(μ T).eval x=0) (ux:ordK(x,U)=0):
  t.net68 (some x)≤((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))+unit60 t.tier.e*ordK(x,m.q):=by
  have fee:=t.pole64Unit76 NL sd m tp aux x hx tx ux
  by_cases he:t.tier.e=14
  ·norm_num[he,unit60] at fee ⊢
   have ht:=Nat.cast_nonneg (α:=ℝ) (ordK(x,T))
   simp only[coe_mapRingHom] at ht
   linarith only[fee,ht]
  by_cases h:t.tier.e=13
  ·norm_num[h,unit60] at fee ⊢
   have hg:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
   have ht:=Nat.cast_nonneg (α:=ℝ) (ordK(x,T))
   have ub:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left T (D.gj 0)) t.tn
   have up:ordK(x,(EuclideanDomain.gcd T (D.gj 0)))≤ordK(x,T):=by
    apply (le_rootMultiplicity_iff (Polynomial.map_ne_zero t.tn)).mpr
    exact (pow_rootMultiplicity_dvd _ _).trans (map_dvd μ (EuclideanDomain.gcd_dvd_left _ _))
   have u:(ordK(x,(EuclideanDomain.gcd T (D.gj 0))):ℝ)≤ordK(x,T):=by exact_mod_cast up
   simp only[coe_mapRingHom] at u ht
   have pos:=Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))
   simp only[coe_mapRingHom] at pos
   linarith only[fee,u,ht,pos]
  simpa only[if_neg he,if_neg h] using fee

include NL sd in
theorem uAu0
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.net68 (some x)≤(if x∈lowSet D then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases h:(μ r).eval x=0
  ·have z:=t.uAk5 NL sd rn rt aux x h
   have nn:0≤(if x∈lowSet D then uiI t.tier.e else 0):=by
    unfold uiI;split_ifs <;>norm_num
   have nn':0≤unit60 t.tier.e*ordK(x,m.q):=by unfold unit60;split_ifs<;>positivity
   have nn68:0≤(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split_ifs<;>positivity
   have le:(if t.tier.e=13 then (429/16:ℝ) else if t.tier.e=14 then 7071/100 else 40)≤(if t.tier.e=13 then (269/10:ℝ) else if t.tier.e=14 then 7071/100 else 40):=by split_ifs<;>norm_num
   linarith only[z,nn,nn',nn68,mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) (ordK(x,r)))]
  have h':ordK(x,r)=0:=rootMultiplicity_eq_zero h
  have uz:=u3y ur h
  by_cases tx:(μ T).eval x=0
  ·have z:=t.pole64 NL sd m tp aux x hx tx uz
   have nn:0≤(if x∈lowSet D then uiI t.tier.e else 0):=by
    unfold uiI;split_ifs <;>norm_num
   rw[h',uz,Nat.cast_zero,mul_zero,mul_zero,zero_add,sub_zero]
   exact z.trans (le_add_of_nonneg_left nn)
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  have p:=t.uAuz NL m tp rn aux x hx 0 (.inl rfl)
  simp only[h',uz,tz,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
  have nn68:0≤(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))):=by split_ifs<;>positivity
  linarith only[p,nn68]
theorem uAzy:
 (∑x∈places t.W,t.home70 x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.home70 (some x):=by
 rw[places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
   show t.home70 none=0 by simp[home70,zero70],zero_add,Finset.sum_filter]
 refine Finset.sum_congr rfl fun x _=>?_
 split
 ·rfl
 rename_i eq
 have z:token D (some x)=1:=not_not.mp eq
 have n:zero70 D (some x)≠1:=by
  by_cases h:∃i,point i=x
  ·obtain ⟨i,rfl⟩:=h
   rw[token,marks_eq,badge] at z
   rw[zero70,u2K]
   split_ifs at z ⊢<;>omega
  rw[zero70,u7T D h];omega
 simp[home70,n]
def home71 (x:Option L):ℝ:=if t.tier.e=14 then t.home70 x else 0
theorem uCNy:
 (∑x∈places t.W,t.home71 x)=∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.home71 (some x):=by
 by_cases e:t.tier.e=14
 ·simpa only [home71,if_pos e] using t.uAzy
 simp[home71,e]
include NL sd in
theorem uCDR
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.net68 (some x)+t.home71 (some x)≤(if x∈lowSet D then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  have fee:=t.uAu0 NL sd m tp rn ur rt aux x hx
  by_cases he:t.tier.e=14
  case neg=>simpa only[home71,if_neg he,add_zero] using fee
  by_cases h:T=1∧zero70 D (some x)=1
  case neg=>simpa only[home71,home70,if_pos he,if_neg h,add_zero] using fee
  by_cases gp:0<varG W₀ t.tier.G a (some x)
  case neg=>simpa only[home71,home70,if_pos he,if_pos h,if_neg gp,add_zero] using fee
  rw[home71,if_pos he,home70,if_pos h,if_pos gp]
  have on:∃i,point i=x:=by
    by_contra off
    have e:=h.2
    simp [zero70,u7T D off] at e
  have rx:(μ r).eval x≠0:=fun eq=>t.miss60 sd x eq on
  have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
  have zero:marksLow D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[zero70,u2K] at e
    rw[u0n,badgeLow]
    split_ifs at e ⊢<;>omega
  have tx0:tord (μ T) (some x)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.uD0F NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
    (.inr he) tx0 gp x rfl h.2
  have bd:=m.finite t.ct tp aux x hx dv
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at bd
  have bound:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[show tord (μ T) (some x)=ordK(x,T) from rfl,tz] at p
  have nn:0≤(if x∈lowSet D then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
  rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),tz,u3y ur rx]
  have ng:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
  rw[he] at nn
  norm_num[he,unit60,uc2] at p ⊢
  simp only[coe_mapRingHom] at ng bound
  linarith only[p,nn,bound,ng,Nat.cast_nonneg (α:=ℝ) d]

/-- Every root of T is retained.  This equality allows the coefficient
of its degree to be negative in the global estimate. -/
theorem uA8n (tp:uh7 D T):
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),ordK(x,T))=T.natDegree:=by
  have inc:(μ T).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have tx:(μ T).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   refine Finset.mem_filter.mpr ⟨by simp only[W,Finset.mem_union];tauto,?_⟩
   by_cases ongrid:∃j:I,point j=x
   case neg=>rw[token,off_marks D ongrid];omega
   obtain ⟨j,rfl⟩:=ongrid
   change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)=0 at tx
   rw[eval_map_apply] at tx
   have miss:¬2≤D.k j:=fun h=>tp.clear j h ((_root_.map_eq_zero_iff ι (ι).injective).mp tx)
   rw[token,marks_eq,badge,if_neg miss];omega
  have z:=sumRoot _ (μ T) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
/-- Sites where T vanishes have already been charged by pole64. In counting
the low-site allowance we keep only the complement of this set of sites. -/
private theorem uD0G (D:ubN) (T:K[X]) (S:Finset L):
    (S.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)).card+ucL D T≤D.n1:=by
  let U:=Finset.univ.filter (fun j:I=>D.k j=1)
  let V:=U.filter (fun j=>T.eval (BinaryIRSProfile.domain j)=0)
  have e:V.card=ucL D T:=by simp only[V,U,Finset.filter_filter,ucL]
  have h:S.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)⊆(U\V).image point:=by
    intro x hx
    obtain ⟨_,mem,ne⟩:=Finset.mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp mem
    refine Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,rfl⟩
    intro bad
    have y:=(Finset.mem_filter.mp bad).2
    apply ne
    change eval (ι (BinaryIRSProfile.domain i)) (T.map ι)=0
    rw[eval_map_apply,y,map_zero]
  have c:=(Finset.card_le_card h).trans Finset.card_image_le
  rw[← e]
  have hz:=Finset.card_sdiff_add_card_eq_card (show V⊆U from Finset.filter_subset _ _)
  unfold n1
  have ue:U.card=(Finset.univ.filter fun j:I=>D.k j=1).card:=rfl
  rw[←ue]
  omega
include NL sd in
theorem uBcl
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.net68 (some x)+t.home71 (some x)≤(if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases tx:(μ T).eval x=0
  ·have notr:(μ r).eval x≠0:=by
     intro rx
     have co:=rt.map μ
     obtain ⟨a,b,h⟩:=co
     apply_fun Polynomial.eval x at h
     rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
     exact zero_ne_one h
   have tr:T≠1:=by intro e;rw[e,map_one,eval_one] at tx;exact one_ne_zero tx
   have uz:=u3y ur notr
   have p:=t.pole64 NL sd m tp aux x hx tx uz
   simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,home71,home70,tr,
    false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from notr),
    uz,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add]
   exact p
  simpa only[tx,ne_eq,not_false_eq_true,and_true] using
    t.uCDR NL sd m tp rn ur rt aux x hx
include NL sd in
private theorem uBclUnit76
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1) (e:t.tier.e=14):
  t.net68 (some x)+t.home71 (some x)≤(if x∈lowSet D ∧ (μ T).eval x≠0 then (69:ℝ) else 0)+
   (31*(ordK(x,U):ℝ)-(2121/20)*ordK(x,T)+14*ordK(x,(EuclideanDomain.gcd T (D.gj 0)))-
    (7071/100)*ordK(x,r)+(17/3)*ordK(x,m.q)):=by
  have ln:0≤(if x∈lowSet D ∧ (μ T).eval x≠0 then (69:ℝ) else 0):=by split <;>norm_num
  by_cases tx:(μ T).eval x=0
  ·have notr:(μ r).eval x≠0:=by
     intro rx
     obtain ⟨a,b,h⟩:=rt.map μ
     apply_fun Polynomial.eval x at h
     rw[eval_add,eval_mul,eval_mul,tx,rx,mul_zero,mul_zero,add_zero,eval_one] at h
     exact zero_ne_one h
   have tr:T≠1:=by intro z;rw[z,map_one,eval_one] at tx;exact one_ne_zero tx
   have p:=t.pole64Unit76 NL sd m tp aux x hx tx (u3y ur notr)
   simp only[tx,ne_eq,not_true_eq_false,and_false,if_false,home71,home70,tr,
    false_and,ite_self,rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from notr),
    u3y ur notr,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add,e,if_pos rfl] at p ⊢
   norm_num at p
   simp only[coe_mapRingHom]
   linarith only[p]
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  by_cases rx:(μ r).eval x=0
  ·have fee:=t.uAk5 NL sd rn rt aux x rx
   have off:=t.miss60 sd x rx
   have hz:t.home71 (some x)=0:=by simp[home71,home70,zero70,u7T D off]
   simp only[e,if_pos rfl,if_false,if_true,tz,Nat.cast_zero,mul_zero,sub_zero] at fee
   norm_num at fee
   rw[hz,add_zero,tz,Nat.cast_zero,mul_zero,sub_zero]
   simp only[coe_mapRingHom] at ln ⊢
   linarith only[fee,ln]
  have rz:ordK(x,r)=0:=rootMultiplicity_eq_zero rx
  have uz:ordK(x,U)=0:=u3y ur rx
  have tt:tord (μ T) (some x)=0:=tz
  simp only[rz,uz,tz,Nat.cast_zero,mul_zero,sub_zero,zero_add]
  have ng:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
  by_cases li:x∈lowSet D
  ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp li
   have jl:D.k j=1:=(Finset.mem_filter.mp hj).2
   have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
    change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
    rw[eval_map_apply] at tx
    exact ((_root_.map_ne_zero_iff ι ι.injective).mp tx)
   obtain ⟨d,div,fee⟩:=t.uCWD NL j jl cl 0 (.inl rfl)
   have fin:=m.finite t.ct tp aux (point j) hx div
   rw[uz,tz] at fin
   have qd:3*(d:ℝ)≤ordK(point j,m.q):=by exact_mod_cast (by omega:3*d≤ordK(point j,m.q))
   have hz:t.home71 (some (point j))=0:=by simp[home71,home70,zero70,u2K,jl]
   have fn:point j∈lowSet D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
   rw[hz,add_zero,if_pos ⟨fn,tx⟩]
   norm_num[e,uiI] at fee
   have pay:=t.u7b (some (point j))
   linarith only[fee,pay,qd,ng]
  have zero:∀y,some x=some y→marksLow D T y=0:=by
   intro y eq
   obtain rfl:=Option.some.inj eq
   by_cases on:∃j:I,point j=x
   case neg=>exact u7v D T on
   obtain ⟨j,rfl⟩:=on
   rw[u0n,badgeLow,if_neg]
   rintro (k|⟨ll,_⟩)
   ·apply hx
    rw[token,marks_eq,badge,if_pos k]
   exact li (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ll⟩,rfl⟩)
  by_cases h:T=1∧zero70 D (some x)=1∧0<varG W₀ t.tier.G a (some x)
  ·obtain ⟨T1,one,gp⟩:=h
   obtain ⟨d,div,fee⟩:=t.uD0F NL (some x) hx zero (.inr e) tt gp x rfl one
   have fin:=m.finite t.ct tp aux x hx div
   rw[uz,tz] at fin
   have qd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
   rw[if_neg (fun hx=>li hx.1),zero_add]
   rw[home71,if_pos e,home70,if_pos ⟨T1,one⟩,if_pos gp]
   simp only[uc2,e]
   have t0:tord (T.map ι) (some x)=0:=tt
   norm_num[e,t0,Fintype.card_coe] at fee ⊢
   simp only[coe_mapRingHom] at qd ng ⊢
   linarith only[fee,qd,ng]
  have hz:t.home71 (some x)=0:=by
   unfold home71 home70
   rw[if_pos e]
   by_cases hj:T=1∧zero70 D (some x)=1
   ·rw[if_pos hj,if_neg (fun gp=>h ⟨hj.1,hj.2,gp⟩)]
   rw[if_neg hj]
  obtain ⟨d,div,fee⟩:=t.uAnF NL (some x) hx zero
  have fin:=m.finite t.ct tp aux x hx div
  rw[uz,tz] at fin
  have qd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[hz,add_zero,if_neg (fun hx=>li hx.1),zero_add]
  have t0:tord (T.map ι) (some x)=0:=tt
  norm_num[e,t0] at fee
  linarith only[fee,qd,ng,Nat.cast_nonneg (α:=ℝ) d]

include NL sd in
theorem uCDQ
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,t.net68 (some x))+(∑x∈S,t.home71 (some x))≤uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0)+
   (if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*U.natDegree+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+unit60 t.tier.e*(C₁:ℝ) ∧
   earmark D T r U+C₁+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.uBcl NL sd m tp rn ur rt aux x (no x hx))
   have b:(∑x∈S₁,if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)≤uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=uD0G D T S₁
    have ee:(((S₁.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))≤D.n1:=by exact_mod_cast e
    by_cases he:t.tier.e=14
    ·rw[he,if_pos rfl,show uiI 14=69 by norm_num[uiI]]
     linarith only[ee,Nat.cast_nonneg (α:=ℝ) (ucL D T)]
    simp only[if_neg he,sub_zero]
    exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) ee)
      (by unfold uiI;split_ifs<;>norm_num)
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.uA8n tp
   split_ifs at a b ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
theorem uCXI (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (k:ℕ)
  (fee:x≤uiI k*n-(if k=14 then 62*(j:ℝ) else 0)+(if k=13 then 17 else if k=14 then 31 else 55/2)*u+((if k=14 then ((-211/2):ℝ) else if k=13 then (-165/16) else 3)*t+(if k=14 then (15:ℝ) else if k=13 then 33/2 else 0)*g)-(if k=13 then 429/16 else if k=14 then 7071/100 else 40)*b+unit60 k*(q:ℝ))
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 19 else if k=14 then 68/5 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+unit60 k*(l:ℝ)≤(if k=13 then 17 else if k=14 then 31 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*unit60 k*i+((if k=14 then ((-211/2):ℝ) else if k=13 then (-165/16) else 3)*t+(if k=14 then (15:ℝ) else if k=13 then 33/2 else 0)*g)-(if k=13 then 429/16 else if k=14 then 7071/100 else 40)*b+
  unit60 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(if k=14 then 62*(j:ℝ) else 0):=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  unfold unit60 at fee ⊢
  split_ifs at fee sky ⊢<;> (try omega) <;>linarith only[fee,sky,r',rSky']
include NL sd in
theorem uD0C
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  ((∑x∈(places t.W).filter (fun x=>¬token D x=1),t.net68 x)+(∑x∈places t.W,t.home71 x))+
   unit60 t.tier.e*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0):=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.uCDQ NL sd m tp rn ur rt aux
  obtain ⟨v,dv,sky⟩:=t.uAnF NL none (by rw[token];omega) (by simp)
  rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=uAlM f H M t.ct dv
  rw[t.uD0E,t.uCNy,add_assoc (t.net68 none)]
  exact uCXI U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ t.tier.e fee fin sky u
include NL sd in
theorem uC94
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈places t.W,t.net68 x)+(∑x∈places t.W,t.home71 x)
   ≤(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
   tag60 t.tier.e*(tags47 D).card+(if t.tier.e=14 then 28 else 37)*D.n3+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else 0):=by
  have a:=t.uD0C NL sd f fc tp jet nodes rn un ur rt cp d H M aux
  have b:=t.uCWv NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.net68)
  linarith only[a,b,c]
include NL sd in
private theorem uCDQUnit76
  (e:t.tier.e=14)
  (f:Twin s) (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0) (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  let S₁:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S₁,t.net68 (some x))+(∑x∈S₁,t.home71 (some x))≤
   (69:ℝ)*D.n1-62*(ucL D T:ℝ)+31*U.natDegree-(2121/20)*T.natDegree+
   14*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(7071/100)*r.natDegree+
   (17/3)*(C₁:ℝ)+0 ∧
  earmark D T r U+C₁+(∑j∈ugY D,rootMultiplicity (BinaryIRSProfile.domain j) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.uBclUnit76 NL sd m tp rn ur rt aux x (no x hx) e)
   have b:(∑x∈S₁,if x∈lowSet D∧(μ T).eval x≠0 then (69:ℝ) else 0)≤
    (69:ℝ)*D.n1-62*(ucL D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have d:(((S₁.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))≤D.n1:=by
     exact_mod_cast uD0G D T S₁
    linarith only[d,Nat.cast_nonneg (α:=ℝ) (ucL D T)]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.uA8n tp
   linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le

private theorem uCXIUnit76 (u b t i a h j f n e c g v q l:ℕ) (x y bonus:ℝ)
  (fee:x≤(69:ℝ)*n-62*(j:ℝ)+31*u-(2121/20)*t+14*g-(7071/100)*b+(17/3)*q+bonus)
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(68:ℝ)/5*v)
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+(17/3:ℝ)*l≤31*(u:ℝ)+68*i-(2121/20)*t+14*g-(7071/100)*b+
   (17/3)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+
   69*n-62*(j:ℝ)+bonus:=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  linarith only[fee,sky,r',rSky']

include NL sd in
private theorem uC94Unit76 (e:t.tier.e=14)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈places t.W,t.net68 x)+(∑x∈places t.W,t.home71 x)≤
   31*(U.natDegree:ℝ)+68*ix-(2121/20)*T.natDegree+14*((EuclideanDomain.gcd T (D.gj 0)).natDegree:ℝ)-(7071/100)*r.natDegree+
   (17/3)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
   28*D.n3+69*D.n1-62*(ucL D T:ℝ):=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.uCDQUnit76 NL sd e f m tp rn ur rt aux
  obtain ⟨v,dv,sky⟩:=t.uAnF NL none (by rw[token];omega) (by simp)
  rw[show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have sk:t.net68 none≤(68:ℝ)/5*v:=by simpa [e] using sky
  let S₁:=t.W.filter (fun x=>¬token D (some x)=1)
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  have u:=uAlM f H M t.ct dv
  have pay:=uCXIUnit76 U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ _ fee fin sk u
  have high:=Finset.sum_le_sum (s:=ugY D) fun j hj=>t.uCnyUnit76 NL clear f j (Finset.mem_filter.mp hj).2 e
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,high_mass,←Nat.cast_sum] at high
  have total:=Finset.sum_filter_add_sum_filter_not (s:=places t.W) (fun x=>token D x=1) t.net68
  rw[t.uCWq,t.uD0E] at total
  rw[t.uCNy]
  linarith only[pay,high,total]


end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
open ubi ucD uco.Grove
variable {I:Type} [Fintype I] [Infinite L] {P Q:I→ L[X]}
namespace Outside
theorem uBVc {v:ℕ} (pos:0< Fintype.card I)
  (lo:13≤ e) (hi:e≤15) (hd:g.natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant g B 4 e ≠0) (hn:g.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (qu:∀i,(Q i).eval 0≠0)
  (fn:∀i,form g 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form g 4 (P i) (Q i))+2*v) ∣form B e (P i) (Q i))
  (low:(g.coeff 4).eval 0=0) (top:(B.coeff e).eval 0=0):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form g 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(ueJ e/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant g B 4 e)-3*(ueJ e/n)^2*(∑i,∑j,kernel P Q M i j)≤ -1:=by
  intro n a M
  have re:Repair g B e P Q a (fun _=>0) 0 (2*v) 0 0:=
   ⟨.inl (fun _=>rfl),hd,bd,rn,.inl hn,fun p=>⟨rfl,vp (by omega)⟩,qn,
    fun i=>.inr (qu i),fn,fun i=>rfl,raw,fun h=>by omega⟩
  have cap (i:I):3*a i+2*v+0*0≤ M i:=by simp[M,capV]
  have data:Inputs g B 4 e P Q a (demand a (fun _=>0) (2*v) 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs cap
  have fr (hv:0<2*v):B.map (evalRingHom 0)≠0∧Seal g B 4 e P Q a (demand a (fun _=>0) (2*v) 0):=by
   refine ⟨vp (by omega),?_⟩
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*a j+demand a (fun _=>0) (2*v) 0 j=3*a j+2*v by unfold demand;omega]
   exact raw j
  have sh:fan54 P Q (fun _=>0) 3:=
   ⟨∅,by simp,fun _=>0,fun _ h=>False.elim (Nat.zero_ne_one h),fun _ _ h=>False.elim (Nat.zero_ne_one h)⟩
  have q:=data.uDhs (fun _=>by simp) sh re.trial (V:=2*v) (c:=0) (fun i=>rfl) fr
    hd hn low top qu 0 (ueJ e/n) (by norm_num)
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have w:=fee68 (n:=n) (credit:=0) (z:=ueJ e) (a:=∑i,(a i:ℝ)) (b:=∑i,(a i:ℝ)) (c:=0) (t:=0) (v:=v)
    (K:=∑i,∑j,kernel P Q M i j) (by unfold n;exact_mod_cast pos) 0 (le_refl _) (.inl ⟨rfl,rfl⟩) lo hi (2*v) 0
    (by simp) (.inr rfl) (by omega) (R:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1)
    (S:=(rootMultiplicity 0 (resultant g B 4 e):ℝ)-1) (by simp) (by simpa only [Nat.sub_zero,n] using q)
  simp only[Nat.cast_zero,mul_zero,add_zero] at w
  have wp:0≤(if e=13 ∧ (if e=13 then (24:ℝ) else 28) =19 then 8 else if e=14 ∧ (if e=13 then (24:ℝ) else 28)=68/5 ∧ True then 8 else 0)*(v:ℝ):=by split_ifs<;>positivity
  linarith only[w,wp]
end Outside
namespace Frame
variable {w G H J:ℕ} {h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem far60 (pos:0< Fintype.card I) (lo:13≤ e) (hi:e≤15) (x:Option L)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (qu:∀i,(dn Q x i).eval 0≠0)
  (low:((chart w H h x).coeff 4).eval 0=0) (top:((chart w J B x).coeff e).eval 0=0)
  (prim:(chart w H h x).map (evalRingHom 0)≠0)
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  let n:ℝ:=Fintype.card I
  6*(ueJ e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+uhc e*varG w G g x-
   varRes w H J e h B x-3*(ueJ e/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)≤ -1:=by
  have n:=chart_ne f.hSheet.gn w H x
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  unfold metric
  rw[pe]
  exact Outside.uBVc pos lo hi hd bd rn prim (f.posPrim x)
    (fun i=>uni_ne (f.sheet.qn i) _ _) qu fn raw low top
end Frame
end
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial ubi
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
theorem uDjG {h f B g:BiPoly L} (j:Jet51 h f B g)
  (hd:h.natDegree=4) (fd:f.natDegree≤5) (bd:B.natDegree≤13)
  (ad:g.natDegree=0) (mid:∃b:L[X],b≠0∧hasseDeriv 2 h=C b):
  h.coeff 4∣B.coeff 13:=by
  obtain ⟨b,_,hy⟩:=mid
  have dv:h∣B.derivative+g^2*(f^2*hasseDeriv 2 h):=by
    obtain ⟨a,e⟩:=j.aligned
    unfold J51 at e
    refine ⟨g^2*a-(D51 h f g)^2-g^2*(h*Hxx51 h+f*dXBi h.derivative),?_⟩
    linear_combination e
  rw[hy] at dv
  let p:=g^2*(f^2*C b)
  have dp:p.natDegree≤10:=by
    calc
     _≤(g^2).natDegree+(f^2*C b).natDegree:=natDegree_mul_le
     _≤2*g.natDegree+(2*f.natDegree+(C b).natDegree):=by
       rw[natDegree_pow]
       exact Nat.add_le_add_left (natDegree_mul_le.trans (by rw[natDegree_pow])) _
     _≤10:=by rw[ad,natDegree_C];omega
  let z:=B.derivative+p
  have zd:z.natDegree≤12:=by
    exact natDegree_add_le _ _ |>.trans (max_le ((natDegree_derivative_le B).trans (by omega)) (by omega))
  have d:h.coeff 4∣z.coeff 12:=by
   rcases lt_or_eq_of_le zd with less|eq
   ·rw[coeff_eq_zero_of_natDegree_lt less];exact dvd_zero _
   change h∣z at dv
   rw[←hd,←eq]
   change h.leadingCoeff∣z.leadingCoeff
   obtain ⟨q,hq⟩:=dv
   rw[hq,leadingCoeff_mul];exact dvd_mul_right _ _
  have one:(↑(13:ℕ):L[X])=1:=by rw[CharTwo.natCast_eq_mod];norm_num
  unfold z at d
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (dp.trans_lt (by decide:10<12)),add_zero,
    coeff_derivative,←Nat.cast_succ,show Nat.succ 12=13 from rfl,one,mul_one] at d
  exact d
end ProximityPrize.SubmissionBinaryLower.ucH
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open ugW
theorem uAUd {A a:BiPoly K} {V:Finset RatK}
  (t:Survey D T ix b dL (a.map μ) (A.map μ)) (f:Twin s)
  (recov:Recovered d D.f1 D.f0 A a 1300 V) (he:t.tier.e=13):
  μ (D.gj 2)∣(A.map μ).coeff 13:=by
  have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
  have ad:a.natDegree=0:=(natDegree_map_eq_of_injective mi a).symm.trans t.tier.gd
  have bd:A.natDegree≤13:=(natDegree_map_eq_of_injective mi A).symm.trans_le (t.tier.bd.trans he.le)
  have fd:D.f0.natDegree≤5:=(natDegree_map_eq_of_injective mi D.f0).symm.trans_le t.ct.fc
  have h:=uDjG recov.jet D.uhq fd bd ad (hmid44 f)
  rw[show D.f1.coeff 4=D.gj 2 from D.ukh 2] at h
  rw[coeff_map]
  exact map_dvd μ h
include NL in
theorem uCCz (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (x:L) (off:¬∃i,point i=x) (tx:(μ T).eval x≠0)
  (vx:(μ (D.gj 2)).eval x=0)
  (pr:(chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0):
  t.uk6 (some x)≤ -1:=by
  have tok:token D (some x)=0:=by rw[token,off_marks D off]
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,u7v D T off,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  have qu (i:↥t.labels):(dn t.Q (some x) i).eval 0≠0:=by
   obtain ⟨R,dv,_,_,cop⟩:=t.clean i
   have rn: R.eval x≠0:=by
    refine (pair_good cop x).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   rw[dn,uni,taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have low:((chart W₀ H₀ h₀ (some x)).coeff 4).eval 0=0:=by
    rw[Push.chart,coeff_map,hh]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact vx
  have top:((chart W₀ t.tier.J A (some x)).coeff t.tier.e).eval 0=0:=by
    rw[Push.chart,coeff_map,he]
    change (taylor x _).eval 0=0
    rw[taylor_eval,zero_add];exact eval_eq_zero_of_dvd_of_eval_eq_zero div vx
  have pay:=t.frame.far60 n t.tier.low t.tier.high (some x)
   (by
    intro i
    have w:=t.raw NL (some x) i
    rw[show tord (μ T) (some x)=0 from rootMultiplicity_eq_zero tx,mul_zero,pow_zero,one_mul] at w
    exact w) qu low top pr p px
  unfold uk6
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tok,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at pay
  exact pay
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFarSite60

section
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial
open ubi ucD uco.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
-- surcharge70 applies only to the unmarked-site estimate.
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem zeroT13 [Fintype I] [Infinite L] (pos:0< Fintype.card I)
  (he:e=13) (tt:t=0) (z:ℝ) (ze:z=ueJ e) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+uhc e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
 ≤17*(c:ℝ):=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have bn:B≠0:=by intro e0;rw[e0] at rn;simp at rn
  obtain ⟨r,G,fac,pr⟩:=primitiveFactor bn
  have sp:v=0∨r=0:=by
   by_cases hv:v=0
   ·exact .inl hv
   right
   by_contra hr
   apply vp (by omega)
   simp [fac,hr]
  have nz:G≠0:=by intro f;rw[f,Polynomial.map_zero] at pr;contradiction
  have gd:G.natDegree≤e:=by
   rw[fac,natDegree_mul (C_ne_zero.mpr (pow_ne_zero r X_ne_zero)) nz,natDegree_C,zero_add] at bd
   exact bd
  have rn0:resultant (C (X^c)*h) G 4 e≠0:=by
   rw[fac,resultant_C_mul_right] at rn
   exact right_ne_zero_of_mul rn
  let V:=3*c+2*v-(2*t+r)
  let k:=2*t+r-(3*c+2*v)
  have net:V+2*t+r=3*c+2*v+k:=by unfold V k;omega
  have re:Repair h (C (X^k)*G) e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,(natDegree_C_mul_le _ _).trans gd,(costs rn0 _).1,Or.inl hn,?_,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   ·intro pos
    rw[show k=0 by unfold V at pos;unfold k;omega,pow_zero,C_1,one_mul]
    exact ⟨rfl,pr⟩
   intro i
   have g:=raw i
   rw[fac,formC G e (P i) (Q i) (X^r),←mul_assoc,←pow_add] at g
   rw[formC]
   have cancel:X^(2*t+r)≠(0:L[X]):=pow_ne_zero _ X_ne_zero
   apply (mul_dvd_mul_iff_left cancel).mp
   rw[←pow_add,mul_left_comm]
   change X^(2*t+r+(3*b i+V))∣X^k*(X^(2*t+r)*form G e (P i) (Q i))
   have ii:2*t+r+(3*b i+V)=k+(3*a i+2*v):=by rw[eq];omega
   rw[ii,pow_add]
   exact mul_dvd_mul_left _ g
  have m (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e):ℝ)+(c:ℝ)*e+4*r=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+4*k:=by
   have hr:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
     rootMultiplicity 0 (resultant (C (X^c)*h) G 4 e)+r*4:=by
    rw[fac,resultant_C_mul_right,←pow_mul,mul_comm]
    simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=r*4) rn0
   exact_mod_cast (show rootMultiplicity 0 (resultant h (C (X^k)*G) 4 e)+c*e+4*r=
     rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)+4*k by have:=(costs rn0 k).2;omega)
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  have np:0<n:=by unfold n;exact_mod_cast pos
  have sum:(V:ℝ)+2*t+r=3*c+2*v+k:=by exact_mod_cast net
  have h:6*(z/n)*((∑i,(b i:ℝ))+n*((V:ℝ)/3))=
    6*(z/n)*(∑i,(a i:ℝ))-6*z*c+2*z*V:=by rw[te];field_simp;ring
  rw[h] at q
  subst e t z
  norm_num [ueJ,uhc] at q cost sum ⊢
  rcases sp with sp|sp
  ·have av:(v:ℝ)=0:=by exact_mod_cast sp
   linarith only[av,q,cost,sum,Nat.cast_nonneg (α:=ℝ) V]
  have ar:(r:ℝ)=0:=by exact_mod_cast sp
  linarith only[ar,q,cost,sum,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v,Nat.cast_nonneg (α:=ℝ) k]
end
end Outside
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem zeroT13 [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=ueJ e)
  (he:e=13) (x:Option L) (T:L[X]) (tt:tord T x=0)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+uhc e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    ≤17*(c:ℝ):=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (uuZ _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  exact Outside.zeroT13 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos he tt z ze hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
end Frame
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end
end
section UnitFlexFarSum60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
def u8V (D:ubN) (r T:K[X]):Finset L:=
 (μ (D.gj 2)).roots.toFinset.filter fun x=>((¬∃i,point i=x)∨(∃i,point i=x∧D.k i=1))∧(μ r).eval x≠0∧(μ T).eval x≠0
theorem uDHI (un:U≠0) (tn:T≠0) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V):
  (denominator (D.gj 2)).natDegree≤(u8V D r T).card+
    ((tags47 D).card+D.n0)+U.natDegree+T.natDegree:=by
  let O:=(μ (D.gj 2)).roots.toFinset
  let L₀:=Finset.univ.filter fun i:I=>D.k i=0
  let G:=((tags47 D) ∪ L₀).image point
  have upper:G.card≤(tags47 D).card+D.n0:=by
   unfold G n0
   exact Finset.card_image_le.trans (Finset.card_union_le (tags47 D) L₀)
  have mass:(denominator (D.gj 2)).natDegree≤O.card:=by
   rw[unq ι (D.gj 2) D.ucc O (Finset.Subset.refl _)]
   exact (Finset.sum_le_sum (fun x (_:x∈O)=>show ((D.gj 2).map ι).rootMultiplicity x%2≤1 by omega)).trans (by simp)
  have sub:O⊆u8V D r T∪G∪(μ U).roots.toFinset∪(μ T).roots.toFinset:=by
   intro x hx
   by_cases tx:(μ T).eval x=0
   ·exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr tn)).mpr tx))
   apply Finset.mem_union_left
   by_cases rx:(μ r).eval x=0
   ·obtain ⟨V,eq,cp⟩:=aux
    have vg:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    have nv:(μ V).eval x≠0:=by
     intro hv
     obtain ⟨m,n,e⟩:=cp.map μ
     have g:=congrArg (eval x) e
     simp only [eval_add,eval_mul,rx,hv,mul_zero,add_zero,eval_one] at g
     exact zero_ne_one g
    rw[eq,map_mul,eval_mul] at vg
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
     ((mem_roots ((Polynomial.map_ne_zero_iff (ι).injective).mpr un)).mpr ((mul_eq_zero.mp vg).resolve_right nv)))
   apply Finset.mem_union_left
   by_cases st:∃i,point i=x
   case neg=>exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inl st,rx,tx⟩)
   obtain ⟨i,rfl⟩:=st
   by_cases low:D.k i=1
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,.inr ⟨i,rfl,low⟩,rx,tx⟩)
   apply Finset.mem_union_right
   refine Finset.mem_image.mpr ⟨i,?_,rfl⟩
   have q:((D.gj 2).map ι).eval (point i)=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
   rw[point,eval_map_apply] at q
   have h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0:=((_root_.map_eq_zero_iff ι (ι).injective).mp q)
   simp only[L₀,tags47,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,h,and_true,true_and]
   omega
  have roots (p:K[X]):(μ p).roots.toFinset.card≤p.natDegree:=
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw[coe_mapRingHom,natDegree_map]))
  refine mass.trans ((Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (roots T))))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left upper _)) (roots U))
theorem uDHJ (r:K[X]):
  u8V D r T⊆t.W.filter (fun x=>¬token D (some x)=1):=by
  intro x hx
  obtain ⟨m,off,_⟩:=Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨t.uCSC m,?_⟩
  rcases off with off|⟨i,rfl,lo⟩
  ·rw[token,off_marks D off];omega
  rw[token,marks_eq,badge,if_neg (by omega:¬2≤D.k i)]
  omega
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 1100000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include NL in
theorem atZero13 (he:t.tier.e=13) (x:Option L) (hx:¬token D x=1) (tt:tord (μ T) x=0)
  (zero:∀y,x=some y→ marksLow D T y=0):
  ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.uk6 x≤17*(c:ℝ):=by
  have tx:token D x=0:=by have:=token_le D x;omega
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,wage,zero y rfl,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.zeroT13 n rfl he x (μ T) tt (t.raw NL x) p px
  refine ⟨c,div,?_⟩
  unfold uk6
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at fee
  exact fee
include NL in
theorem uBEf
  (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:marksLow D T x=0):
  t.uk6 (some x)+(ordK(x,m.q):ℝ)/3≤
   unit60 t.tier.e*ordK(x,m.q):=by
  obtain ⟨d,dv,p⟩:=t.atZero13 NL he (some x) hx (rootMultiplicity_eq_zero tx) (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero)
  have b:=m.finite t.ct tp aux x hx dv
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  norm_num[he,unit60] at bd p ⊢
  linarith only[bd,p,Nat.cast_nonneg (α:=ℝ) d]

include NL in
theorem regularHome74
  (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:marksLow D T x=0) (gp:0<varG W₀ t.tier.G a (some x)) (one:idle70 D x=1):
  t.uk6 (some x)+(128/5)/(Fintype.card (↥t.labels):ℝ)*(∑i,(wage t.P t.Q (target D) (idle70 D) (some x) i:ℝ))+(ordK(x,m.q):ℝ)/3≤
   unit60 t.tier.e*ordK(x,m.q):=by
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.uD0F NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero) (.inl he) tz gp x rfl one
  have b:=m.finite t.ct tp aux x hx dv
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[t.net13 he,show tord (μ T) (some x)=ordK(x,T) from rfl,tz] at p
  norm_num[he,unit60] at bd p ⊢
  linarith only[bd,p]

set_option maxHeartbeats 370000
include NL in
private theorem uBEf13Unit76
  (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (vx:(μ (D.gj 2)).eval x=0) (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:marksLow D T x=0):
  t.uk6 (some x)+(ordK(x,m.q):ℝ)/3≤
   (17/3:ℝ)*ordK(x,m.q):=by
  have hh:(h₀).coeff 4=μ (D.gj 2):=by rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  have qu (i:↥t.labels):(dn t.Q (some x) i).eval 0≠0:=by
   obtain ⟨R,dv,_,_,cop⟩:=t.clean i
   have rn: R.eval x≠0:=by
    refine (pair_good cop x).resolve_right ?_
    rw[hh,eval_mul,vx,zero_mul];simp
   rw[dn,uni,taylor_eval,zero_add]
   intro e
   have w:=eval_eq_zero_of_dvd_of_eval_eq_zero dv e
   rw[eval_mul] at w
   exact mul_ne_zero rn tx w
  have cav:∀c:ℕ,0<c→(C (X^c):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x)→
   ∃f:BiPoly L,f.natDegree≤5∧f.map (evalRingHom 0)≠0∧
    ∀i,X^(valueG W₀ H₀ 4 h₀ t.P t.Q (some x) i)∣form f 5 (up W₀ t.P t.Q (some x) i) (dn t.Q (some x) i):=by
   intro c cp div
   have fd:((D.f0.map μ).map (shifted x)).natDegree≤5:=natDegree_map_le.trans t.ct.fc
   refine ⟨_,fd,?_,?_⟩
   ·obtain ⟨u,fac⟩:=div
    have hp:(h₀).map (shifted x)=C (X^c)*u:=fac
    have flat (p:BiPoly L):residue (shiftBi x 0 p)=(p.map (shifted x)).map (evalRingHom 0):=by
     rw[shiftBi,peelShift,C_0,C_0,zero_add,comp_X]
    have pr':=t.ct.prim x
    rw[flat,flat,hp,Polynomial.map_mul,map_C,coe_evalRingHom,eval_pow,eval_X,
      zero_pow cp.ne',C_0,zero_mul] at pr'
    exact pr'.resolve_right (not_not.mpr rfl)
   intro i
   obtain ⟨rk,y,ye,sl,recov⟩:=t.frame.uAFl x (f:=D.f0.map μ) NL t.eq
   have yf:high 0 (y i):=divreg (qu i) (by rw[ye i];exact high.basic _)
   apply formPay (t.frame.sheet.qn i |> fun h=>uni_ne h _ _) (ye i) fd
   rw[sl i]
   have hd: (Push.chart W₀ H₀ h₀ (some x)).natDegree≤4:=
    ((chart_ne t.frame.hSheet.gn W₀ H₀ (some x)).2.trans t.frame.hd).le
   have kh:X^(valueG W₀ H₀ 4 h₀ t.P t.Q (some x) i)∣form (Push.chart W₀ H₀ h₀ (some x)) 4 (up W₀ t.P t.Q (some x) i) (dn t.Q (some x) i):=by
    unfold valueG
    simpa using pow_rootMultiplicity_dvd (form (Push.chart W₀ H₀ h₀ (some x)) 4 (up W₀ t.P t.Q (some x) i) (dn t.Q (some x) i)) (0:L)
   have paid:=valForm (qu i) (uni_ne (t.frame.sheet.qn i) _ _) (ye i) hd kh
   have px:=paid.mul (usU NL yf).1
   simpa only [Nat.add_zero] using px
  have claim:∃c:ℕ,(C (X^c):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x)∧t.uk6 (some x)≤16*(c:ℝ):=by
   have tok:token D (some x)=0:=by have:=token_le D (some x);omega
   let p:=wage t.P t.Q (target D) (marksLow D T)
   have px:p (some x)=fun _=>0:=by funext i;simp only[p,wage,zero,ite_self]
   have n:0< Fintype.card (↥t.labels):=by
    rw[Fintype.card_coe]
    exact lt_of_lt_of_le (by decide:0<70000000) t.n
   obtain ⟨c,div,fee⟩:=t.frame.remote78 n rfl he (some x) (μ T) (rootMultiplicity_eq_zero tx) cav qu (t.raw NL (some x)) p px
   refine ⟨c,div,?_⟩
   unfold uk6
   simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tok,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[metric,px] at fee
   exact fee
  obtain ⟨d,dv,p⟩:=claim
  have b:=m.finite t.ct tp aux x hx dv
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  norm_num[he,unit60] at bd p ⊢
  linarith only[bd,p]

set_option maxHeartbeats 1100000
include NL in
private theorem regularHome13Unit76
  (he:t.tier.e=13) (ur:U∣r^98000) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (rx:(μ r).eval x≠0) (tx:(μ T).eval x≠0) (zero:marksLow D T x=0) (gp:0<varG W₀ t.tier.G a (some x)) (one:idle70 D x=1):
  t.uk6 (some x)+(128/5)/(Fintype.card (↥t.labels):ℝ)*(∑i,(wage t.P t.Q (target D) (idle70 D) (some x) i:ℝ))≤
   (17/3:ℝ)*ordK(x,m.q):=by
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  obtain ⟨d,dv,p⟩:=t.uD0F NL (some x) hx (by rintro y eq;obtain rfl:=Option.some.inj eq;exact zero) (.inl he) tz gp x rfl one
  have b:=m.finite t.ct tp aux x hx dv
  rw[u3y ur rx,tz] at b
  have bd:3*(d:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3*d≤ordK(x,m.q))
  rw[t.net13 he,show tord (μ T) (some x)=ordK(x,T) from rfl,tz] at p
  norm_num[he,unit60] at bd p ⊢
  linarith only[bd,p]

include NL in
private theorem uAuzLow13Unit76
  (he:t.tier.e=13) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (j:I) (kj:D.k j=1) (cl:T.eval (BinaryIRSProfile.domain j)≠0)
  (rx:(μ r).eval (point j)≠0) (hx:¬token D (some (point j))=1)
  (c:ℝ) (hc:c=0∨c=1∧(μ (D.gj 2)).eval (point j)=0∧μ (D.gj 2)∣A.coeff 13)
  (ur:U∣r^98000):
  t.uk6 (some (point j))+c≤uiI t.tier.e+(17/3:ℝ)*ordK(point j,m.q):=by
  obtain ⟨k,dv,fee⟩:=t.uCWD NL j kj cl c (hc.imp_right fun h=>⟨h.1,h.2.1,he,h.2.2⟩)
  have fin:=m.finite t.ct tp aux (point j) hx dv
  have tx:(μ T).eval (point j)≠0:=by
   rw[point,coe_mapRingHom,eval_map_apply]
   exact fun h=>cl ((_root_.map_eq_zero_iff ι ι.injective).mp h)
  simp only[u3y ur rx,rootMultiplicity_eq_zero tx,mul_zero,zero_add] at fin
  have finR:3*(k:ℝ)≤ordK(point j,m.q):=by exact_mod_cast fin
  norm_num[he] at fee
  simp only[he,coe_mapRingHom] at finR ⊢
  linarith only[fee,finR]

include NL sd in
private theorem uBase13Unit76
  (he:t.tier.e=13) {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
  (ur:U∣r^98000) (rt:IsCoprime r T)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.tier.e else 0)+
    (17*(ordK(x,U):ℝ)+((-94/5:ℝ)*ordK(x,T)+(17)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-
     (269/10)*ordK(x,r)+(17/3)*ordK(x,m.q)):=by
  have nonG:=Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0))))
  have posQ:=Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))
  have nonL:0≤(if x∈lowSet D∧(μ T).eval x≠0 then uiI t.tier.e else 0):=by
   unfold uiI
   split_ifs <;> norm_num
  by_cases rx:(μ r).eval x=0
  ·have fee:=t.uAk5 NL sd rn rt aux x rx
   have tz:ordK(x,T)=0:=by
    apply rootMultiplicity_eq_zero
    intro tx
    obtain ⟨i,j,h⟩:=rt.map μ
    have f:=congrArg (eval x) h
    simp only [eval_add,eval_mul,rx,mul_zero,zero_add,eval_one] at f
    rw [show (μ T).eval x=0 from tx, mul_zero] at f
    exact zero_ne_one f
   rw[t.net13 he] at fee
   rw[tz]
   norm_num [he,tz] at fee
   simp only[coe_mapRingHom] at nonG posQ nonL ⊢
   linarith only[fee,nonG,posQ,nonL]
  have rz:ordK(x,r)=0:=rootMultiplicity_eq_zero rx
  have uz:=u3y ur rx
  by_cases tx:(μ T).eval x=0
  ·have fee:=t.pole64Unit76 NL sd m tp aux x hx tx uz
   rw[t.net13 he] at fee
   simp only[he,show ¬(13:ℕ)=14 by decide,if_pos,if_neg,rz,uz,tx, ne_eq, not_true_eq_false, and_false,
    if_false,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero] at fee ⊢
   simpa only[coe_mapRingHom] using fee
  have tz:ordK(x,T)=0:=rootMultiplicity_eq_zero tx
  by_cases lx:x∈lowSet D
  ·obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp lx
   have kj: D.k j=1:=(Finset.mem_filter.mp hj).2
   have jj:point j∈lowSet D:=Finset.mem_image.mpr ⟨j,hj,rfl⟩
   have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
    rw[point,coe_mapRingHom,eval_map_apply] at tx
    exact fun h=>tx (by rw[h,map_zero])
   have fee:=t.uAuzLow13Unit76 NL he m tp aux j kj cl rx hx 0 (.inl rfl) ur
   rw[if_pos ⟨jj,tx⟩]
   simp only[rz,uz,tz,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
   linarith only[fee,nonG]
  have zero:∀y,some x=some y→marksLow D T y=0:=by
   rintro y ⟨rfl⟩
   by_cases h:∃j,point j=x
   case neg=>exact u7v D T h
   obtain ⟨j,rfl⟩:=h
   rw[u0n,badgeLow,if_neg]
   rintro (hj|⟨hj,_⟩)
   ·apply hx
    rw[token,marks_eq,badge,if_pos hj]
   ·apply lx
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  obtain ⟨c,dv,fee⟩:=t.atZero13 NL he (some x) hx tz zero
  have fin:=m.finite t.ct tp aux x hx dv
  simp only[tz,uz,mul_zero,zero_add] at fin
  have finR:3*(c:ℝ)≤ordK(x,m.q):=by exact_mod_cast fin
  rw[if_neg (fun h=>lx h.1)]
  simp only[rz,uz,tz,Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
  linarith only[fee,finR,nonG,Nat.cast_nonneg (α:=ℝ) c]

include NL sd in
private theorem uCDP13Unit76
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)+t.home70 (some x)+(if x∈u8V D r T then (1:ℝ) else 0)≤(if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-94/5) else 3)*ordK(x,T)+(17)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 269/10 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+(17/3:ℝ)*ordK(x,m.q)) :=by
  have fee:=t.uBase13Unit76 NL sd he m tp rn ur rt aux x hx
  simp only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] at fee ⊢
  split
  case isFalse=>
   rw[add_zero,home70]
   split
   case isFalse=>simpa using fee
   rename_i h
   have on:∃i,point i=x:=by
    by_contra off
    have e:=h.2
    simp [zero70,u7T D off] at e
   have rx:(μ r).eval x≠0:=fun eq=>t.miss60 sd x eq on
   have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
   have zero:marksLow D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[zero70,u2K] at e
    rw[u0n,badgeLow]
    split_ifs at e ⊢<;>omega
   by_cases gp:0<varG W₀ t.tier.G a (some x)
   case neg=>simpa only[if_neg gp,add_zero] using fee
   have p:=t.regularHome13Unit76 NL he ur m tp aux x hx rx tx zero gp h.2
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   have nn:0≤(if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   rw[if_pos gp,show uc2 t.tier.e=128/5 by simp[uc2,he]]
   linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   have free:t.home70 (some x)=0:=by
    rcases off with o|⟨j,rfl,kj⟩
    ·simp[home70,zero70,u7T D o]
    simp[home70,zero70,u2K,kj]
   rw[free,add_zero]
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.uAuzLow13Unit76 NL he m tp aux j kj cl rx hx 1 (.inr ⟨rfl,vx,div⟩) ur
    have ll:point j∈lowSet D:=Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩,rfl⟩
    rw[if_pos ⟨ll,tx⟩]
    simp only [rootMultiplicity_eq_zero (show ¬(μ r).IsRoot (point j) from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot (point j) from tx),u3y ur rx,
     Nat.cast_zero,mul_zero,zero_add,add_zero,sub_zero]
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(point j,(EuclideanDomain.gcd T (D.gj 0))))]

   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.uCCz NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
    simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
    rw[he];unfold uiI;norm_num;split_ifs <;>positivity
   have cv:(C (X^1):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3≤ordK(x,m.q))
   have pay:=t.uBEf13Unit76 NL he ur m tp aux x hx vx rx tx (u7v D T off)
   have nn:0≤(if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   linarith only[nn,pay,q,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (varG W₀ t.tier.G a (some x))]
include NL sd in
theorem uCDP
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1):
  t.uk6 (some x)+t.home70 (some x)+(if x∈u8V D r T then (1:ℝ) else 0)≤(if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)+
   ((if t.tier.e=13 then 17 else 55/2)*(ordK(x,U):ℝ)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*ordK(x,T)+(33/2)*ordK(x,(EuclideanDomain.gcd T (D.gj 0))))-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)) :=by
  have fee:=t.uBcl NL sd m tp rn ur rt aux x hx
  rw[t.net13 he,home71,if_neg (show t.tier.e≠14 by omega),add_zero] at fee
  simp only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero] at fee ⊢
  split
  case isFalse=>
   rw[add_zero,home70]
   split
   case isFalse=>simpa using fee
   rename_i h
   have on:∃i,point i=x:=by
    by_contra off
    have e:=h.2
    simp [zero70,u7T D off] at e
   have rx:(μ r).eval x≠0:=fun eq=>t.miss60 sd x eq on
   have tx:(μ T).eval x≠0:=by rw[h.1,map_one,eval_one];exact one_ne_zero
   have zero:marksLow D T x=0:=by
    obtain ⟨j,rfl⟩:=on
    have e:=h.2
    rw[zero70,u2K] at e
    rw[u0n,badgeLow]
    split_ifs at e ⊢<;>omega
   by_cases gp:0<varG W₀ t.tier.G a (some x)
   case neg=>simpa only[if_neg gp,add_zero] using fee
   have p:=t.regularHome74 NL he ur m tp aux x hx rx tx zero gp h.2
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   have nn:0≤(if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   rw[if_pos gp,show uc2 t.tier.e=128/5 by simp[uc2,he]]
   linarith only[p,nn,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (ordK(x,m.q))]
  case isTrue h=>
   obtain ⟨hi,off,rx,tx⟩:=Finset.mem_filter.mp h
   have vx:(μ (D.gj 2)).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp hi)
   have free:t.home70 (some x)=0:=by
    rcases off with o|⟨j,rfl,kj⟩
    ·simp[home70,zero70,u7T D o]
    simp[home70,zero70,u2K,kj]
   rw[free,add_zero]
   rcases off with off|⟨j,rfl,kj⟩
   case inr=>
    have cl:T.eval (BinaryIRSProfile.domain j)≠0:=by
     change eval (ι (BinaryIRSProfile.domain j)) (T.map ι)≠0 at tx
     rw[eval_map_apply] at tx
     exact (_root_.map_ne_zero_iff ι ι.injective).mp tx
    have p:=t.uAuz NL m tp rn aux _ hx 1 (.inr ⟨rfl,vx,he,div,j,rfl,kj,cl⟩)
    rw[t.net13 he] at p
    have ze:ordK(point j,r)=0:=rootMultiplicity_eq_zero rx
    have zt:ordK(point j,T)=0:=rootMultiplicity_eq_zero tx
    have zu:=u3y ur rx
    simp only[ze,zt,zu,Nat.cast_zero,mul_zero,zero_add,sub_zero,add_zero] at p ⊢
    have ll:point j∈lowSet D:=Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,kj⟩,rfl⟩
    rw[if_pos ll] at p;rw[if_pos ⟨ll,tx⟩]
    linarith only[p,Nat.cast_nonneg (α:=ℝ) (ordK(point j,(EuclideanDomain.gcd T (D.gj 0))))]
   have ux:(μ U).eval x≠0:=by
     intro u
     have k:=eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd μ ur) u
     rw[map_pow,eval_pow] at k
     exact pow_ne_zero _ rx k
   by_cases p:(Push.chart W₀ H₀ h₀ (some x)).map (evalRingHom 0)≠0
   ·have z:=t.uCCz NL he div x off tx vx p
    rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx)]
    refine le_trans (b:=0) (by linarith only[z]) ?_
    rw[rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
    simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
    rw[he];unfold unit60 uiI;norm_num;split_ifs <;>positivity
   have cv:(C (X^1):BiPoly L)∣Push.chart W₀ H₀ h₀ (some x):=by
    rw[pow_one]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have b:=congrArg (·.coeff i) (not_not.mp p)
    rw[coeff_map,coe_evalRingHom,coeff_zero] at b
    rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact b
   have k:=m.finite t.ct tp aux x hx cv
   rw[rootMultiplicity_eq_zero (show ¬(μ U).IsRoot x from ux),
    rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx)] at k
   have q:(3:ℝ)≤ordK(x,m.q):=by exact_mod_cast (by omega:3≤ordK(x,m.q))
   have pay:=t.uBEf NL he ur m tp aux x hx rx tx (u7v D T off)
   have nn:0≤(if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0):=by unfold uiI;split_ifs<;>norm_num
   rw[rootMultiplicity_eq_zero (show ¬(μ r).IsRoot x from rx),
     rootMultiplicity_eq_zero (show ¬(μ T).IsRoot x from tx),u3y ur rx]
   simp only[Nat.cast_zero,mul_zero,zero_add,sub_zero]
   linarith only[nn,pay,q,Nat.cast_nonneg (α:=ℝ) (ordK(x,(EuclideanDomain.gcd T (D.gj 0)))),Nat.cast_nonneg (α:=ℝ) (varG W₀ t.tier.G a (some x))]
include NL sd in
theorem uCDO
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,(t.uk6 (some x)+t.home70 (some x)))+(u8V D r T).card≤uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
   (if t.tier.e=13 then 17 else 55/2)*U.natDegree+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+unit60 t.tier.e*(C₁:ℝ) ∧
   earmark D T r U+C₁+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.uCDP NL sd he div ur rt m tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.uDHJ r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈S₁,if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)≤uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=uD0G D T S₁
    have ee:(((S₁.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))≤D.n1:=by exact_mod_cast e
    rw[he,show uiI 13=2721/100 by norm_num[uiI]]
    linarith only[ee]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.uA8n tp
   simp only [Finset.sum_add_distrib]
   split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le

include NL sd in
private theorem uCDO13Unit76
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13) (ur:U∣r^98000) (rt:IsCoprime r T)
  {f:Twin s} (m:Clip f T r U) (tp:uh7 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  let S:=t.W.filter (fun x=>¬token D (some x)=1)
  ∃C₁:ℕ,(∑x∈S,(t.uk6 (some x)+t.home70 (some x)))+(u8V D r T).card≤uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
   (if t.tier.e=13 then 17 else 55/2)*U.natDegree+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-94/5) else 3)*T.natDegree+(17)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 269/10 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+(17/3:ℝ)*(C₁:ℝ) ∧
   earmark D T r U+C₁+
   (∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2))
   ≤f.E.natDegree+2*f.C0.natDegree:=by
  intro S₁
  have no:∀x∈S₁,¬token D (some x)=1:=fun x hx=>(Finset.mem_filter.mp hx).2
  refine ⟨∑x∈S₁,ordK(x,m.q),?_,?_⟩
  ·have a:=Finset.sum_le_sum (s:=S₁) (fun x hx=>t.uCDP13Unit76 NL sd he div ur rt m tp rn aux x (no x hx))
   rw[Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (t.uDHJ r),Finset.sum_const,nsmul_eq_mul,mul_one] at a
   have b:(∑x∈S₁,if x∈lowSet D ∧ (μ T).eval x≠0 then uiI t.tier.e else 0)≤uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ):=by
    rw[←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have e:=uD0G D T S₁
    have ee:(((S₁.filter (fun x=>x∈lowSet D ∧ (μ T).eval x≠0)).card:ℝ)+(ucL D T:ℝ))≤D.n1:=by exact_mod_cast e
    rw[he,show uiI 13=2721/100 by norm_num[uiI]]
    linarith only[ee]
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum] at a
   have bound(p:K[X]):((∑x∈S₁,ordK(x,p):ℕ):ℝ)≤p.natDegree:=by exact_mod_cast Clip.ord_bound S₁ p
   have r':((∑x∈S₁,ordK(x,r):ℕ):ℝ)=r.natDegree:=by exact_mod_cast t.mass60 sd
   have tm:((∑x∈S₁,ordK(x,T):ℕ):ℝ)=T.natDegree:=by exact_mod_cast t.uA8n tp
   simp only [Finset.sum_add_distrib]
   split_ifs at a ⊢<;>linarith only[a,b,bound U,bound (EuclideanDomain.gcd T (D.gj 0)),tm,r']
  rw[add_assoc]
  exact (Nat.add_le_add_left (m.pool S₁ no) _).trans m.deg.le
end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexFarSum60

section UnitFlexSolve60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 1100000
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
theorem uCXJ (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (remote:ℕ) (k:ℕ)
  (fee:x+remote≤uiI k*n-(2721/100)*(j:ℝ)+(if k=13 then 17 else 55/2)*u+((if k=14 then (-15:ℝ) else if k=13 then (-165/16) else 3)*t+(33/2)*g)-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+unit60 k*(q:ℝ) )
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 19 else if k=14 then 68/5 else 27)*(v:ℝ))
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+remote+unit60 k*(l:ℝ)≤(if k=13 then 17 else 55/2)*(u:ℝ)+(if k=14 then 1360/129 else 15)*unit60 k*i+((if k=14 then (-15:ℝ) else if k=13 then (-165/16) else 3)*t+(33/2)*g)-(if k=13 then 429/16 else if k=14 then 121851/2000 else 40)*b+
  unit60 k*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(2721/100)*(j:ℝ):=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  unfold unit60 at fee ⊢
  split_ifs at fee sky ⊢<;> (try omega) <;>linarith only[fee,sky,r',rSky']

private theorem uCXJ13Unit76 (u b t i a h j f n e c g v q l:ℕ)
  (x y:ℝ) (remote:ℕ) (k:ℕ) (hk:k=13)
  (fee:x+remote≤uiI k*n-(2721/100)*(j:ℝ)+(if k=13 then 17 else 55/2)*u+((if k=14 then (-15:ℝ) else if k=13 then (-94/5) else 3)*t+(17)*g)-(if k=13 then 269/10 else if k=14 then 121851/2000 else 40)*b+(17/3:ℝ)*(q:ℝ) )
  (fin:12*b+7*u+18*t+5*g+5*j+q+l≤e+2*c)
  (sky:y≤(if k=13 then 17 else if k=14 then 68/5 else 27)*(v:ℝ))
  (hv:v≤4*i+h ∨ h=i)
  (upper:(e:ℤ)+2*c+18*i+2*h+3*((v-5*i:ℕ):ℤ)≤7*(a:ℤ)-2097166+8*((f:ℤ)+n)):
  y+x+remote+(17/3:ℝ)*(l:ℝ)≤(if k=13 then 17 else 55/2)*(u:ℝ)+(68*(i:ℝ)+17*h)+((if k=14 then (-15:ℝ) else if k=13 then (-94/5) else 3)*t+(17)*g)-(if k=13 then 269/10 else if k=14 then 121851/2000 else 40)*b+
  (17/3:ℝ)*(7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j)+uiI k*n-(2721/100)*(j:ℝ):=by
  have r:3*(v:ℤ)+q+l≤15*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have r':3*(v:ℝ)+q+l≤15*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast r
  have rSky:2*(v:ℤ)+q+l≤10*i+
    (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j):=by omega
  have rSky':2*(v:ℝ)+q+l≤10*i+
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast rSky
  subst k
  norm_num at fee sky ⊢
  have r0:(q:ℝ)+l≤
    (7*(a:ℝ)-2097166+8*((f:ℝ)+n)-(12*b+7*(u:ℝ)+18*t+18*i+2*h+5*g)-5*j):=by
    exact_mod_cast (show (q:ℤ)+l≤
     (7*(a:ℤ)-2097166+8*((f:ℤ)+n)-(12*b+7*(u:ℤ)+18*t+18*i+2*h+5*g)-5*j) by omega)
  rcases hv with hv|rfl
  ·have hh:(v:ℝ)≤4*i+h:=by exact_mod_cast hv
   linarith only[fee,sky,r0,hh]
  linarith only[fee,sky,r',r0]
include NL sd in
theorem uD0A
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.uk6 x)+(∑x∈places t.W,t.home70 x)+
   unit60 t.tier.e*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*unit60 t.tier.e*ix+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
   ((tags47 D).card+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.uCDO NL sd he div ur rt m tp rn aux
  obtain ⟨v,dv,sky⟩:=t.uAnF NL none (by rw[token];omega) (by simp)
  rw[t.net13 he,show tord (μ T) none=0 from rfl,Nat.cast_zero,mul_zero,add_zero] at sky
  have u:=uAlM f H M t.ct dv
  rw[t.uD0D,t.uAzy]
  have z:=uCXJ U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ (u8V D r T).card t.tier.e fee fin sky u
  have rem:((denominator (D.gj 2)).natDegree:ℝ)≤(u8V D r T).card+
    (((tags47 D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
   exact_mod_cast uDHI un t.tn aux (D:=D)
  rw[Finset.sum_add_distrib] at z
  linarith only[z,rem]

include NL sd in
private theorem uD0A13Unit76
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V) :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.uk6 x)+(∑x∈places t.W,t.home70 x)+
   (17/3:ℝ)*((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(68*(ix:ℝ)+17*uhK D ix)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-94/5) else 3)*T.natDegree+(17)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 269/10 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   (17/3:ℝ)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
   ((tags47 D).card+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  obtain ⟨m⟩:=clip_of f fc tp jet t.ct nodes rn un ur rt cp d
  obtain ⟨q,fee,fin⟩:=t.uCDO13Unit76 NL sd he div ur rt m tp rn aux
  obtain ⟨v,dv,sky⟩:=t.atZero13 NL he none (by rw[token];omega) rfl (by simp)
  have u:=uAlM f H M t.ct dv
  rw[t.uD0D,t.uAzy]
  have hv:v≤4*ix+uhK D ix ∨ uhK D ix=ix:=by
    have wa:=ugi.upper_inc t.ct dv 2
    have wb:=ugi.upper_inc t.ct dv 1
    norm_num[cost,wY] at wa wb
    clear * - wa wb
    unfold uhK
    omega
  have z:=uCXJ13Unit76 U.natDegree r.natDegree T.natDegree ix (cost D) (uhK D ix)
   (ucL D T) D.n0 D.n1 f.E.natDegree f.C0.natDegree (EuclideanDomain.gcd T (D.gj 0)).natDegree
   v q _ _ _ (u8V D r T).card t.tier.e he fee fin (by simpa only[he,if_pos] using sky) hv u
  have rem:((denominator (D.gj 2)).natDegree:ℝ)≤(u8V D r T).card+
    (((tags47 D).card:ℝ)+D.n0)+U.natDegree+T.natDegree:=by
   exact_mod_cast uDHI un t.tn aux (D:=D)
  rw[Finset.sum_add_distrib] at z
  linarith only[z,rem]
include NL sd in
theorem uC93
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈places t.W,t.uk6 x)+(∑x∈places t.W,t.home70 x)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*unit60 t.tier.e*ix+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(33/2)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
   tag60 t.tier.e*(tags47 D).card+(if t.tier.e=14 then 182/5 else 37)*D.n3+uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
   ((tags47 D).card+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  have a:=t.uD0A NL sd he div f fc tp jet nodes rn un ur rt cp d H M aux
  have b:=t.uCWu NL clear f
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.uk6)
  linarith only[a,b,c]

include NL sd in
private theorem uC93Unit76
  (he:t.tier.e=13) (div:μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0):
  (∑x∈places t.W,t.uk6 x)+(∑x∈places t.W,t.home70 x)
   ≤(if t.tier.e=13 then 17 else 55/2)*(U.natDegree:ℝ)+(68*(ix:ℝ)+17*uhK D ix)+((if t.tier.e=14 then (-15:ℝ) else if t.tier.e=13 then (-94/5) else 3)*T.natDegree+(17)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 269/10 else if t.tier.e=14 then 121851/2000 else 40)*r.natDegree+
   (17/3:ℝ)*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
    (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
     5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
   tag60 t.tier.e*(tags47 D).card+(if t.tier.e=14 then 182/5 else 26)*D.n3+uiI t.tier.e*D.n1-(2721/100)*(ucL D T:ℝ)+
   ((tags47 D).card+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree):=by
  have a:=t.uD0A13Unit76 NL sd he div f fc tp jet nodes rn un ur rt cp d H M aux
  have b:(∑x∈(places t.W).filter (fun x=>token D x=1),t.uk6 x)≤
   (17/3:ℝ)*(((∑i∈ugY D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)-11*D.n3)+26*D.n3:=by
   rw[t.uCWp]
   have hb:=Finset.sum_le_sum (s:=ugY D) fun i hi=>t.uBGJ13Unit76 NL clear f i (Finset.mem_filter.mp hi).2 he
   have hb1:∀i∈ugY D,0≤((rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℝ)-11*(if 3≤D.k i then (1:ℝ) else 0)):=by
    intro i hi
    split
    ·rename_i pk
     have m:=f.paid51 i 11 ((pow_dvd_pow_of_dvd (loc_factor i (uhr.peaks D) (Finset.mem_filter.mpr
       ⟨Finset.mem_univ _,pk⟩)) _).trans (uhr.peaks_both f))
     rw[mul_one,sub_nonneg]
     exact_mod_cast m
    simp
   have nn:=Finset.sum_nonneg hb1
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,high_mass,←Nat.cast_sum] at hb nn
   linarith only[hb,nn]
  simp only [he,if_pos,if_neg (by decide:¬(13:ℕ)=14),tag60,Nat.cast_ofNat,sub_self,max_self,zero_mul,zero_add] at a ⊢
  have c:=Finset.sum_filter_add_sum_filter_not (s:=places t.W)
    (fun x=>token D x=1) (t.uk6)
  clear * - a b c
  linarith only[a,b,c]
include NL sd in
theorem uAgy (gift:ℝ) (valid:t.Gift70 ℓ gift)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤10665) (hht:H₀≤4587680) (hs:ℓ+ucL D T≤1476660):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=ueJ t.tier.e
  let η:ℝ:=ue3 t.tier.e
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:ℝ:=(if t.tier.e=13 then 17 else if t.tier.e=14 then 31 else 55/2)*(U.natDegree:ℝ)+(if t.tier.e=14 then 1360/129 else 15)*unit60 t.tier.e*ix+((if t.tier.e=14 then ((-211/2):ℝ) else if t.tier.e=13 then (-165/16) else 3)*T.natDegree+(if t.tier.e=14 then (15:ℝ) else if t.tier.e=13 then 33/2 else 0)*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-(if t.tier.e=13 then 429/16 else if t.tier.e=14 then 7071/100 else 40)*r.natDegree+
   unit60 t.tier.e*(7*(cost D:ℝ)-2097166+8*((D.n0:ℝ)+D.n1)-11*D.n3-
      (12*(r.natDegree:ℝ)+7*U.natDegree+18*T.natDegree+18*ix+2*uhK D ix+
       5*(EuclideanDomain.gcd T (D.gj 0)).natDegree)-5*ucL D T)+
   tag60 t.tier.e*(tags47 D).card+(if t.tier.e=14 then 28 else 37)*D.n3+uiI t.tier.e*D.n1-(if t.tier.e=14 then 62*(ucL D T:ℝ) else if t.tier.e=13 then (2721/100)*(ucL D T:ℝ) else 0)+
   (if t.tier.e=13 then (((tags47 D).card:ℝ)+
       D.n0+U.natDegree+T.natDegree-(denominator (D.gj 2)).natDegree) else 0)
  6*z*(ht+4*width'+η*(1476660-(ℓ:ℝ)-ucL D T))-3*z^2*(w+2*width')≤
   budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317) else 0)-(if t.tier.e=13∨t.tier.e=14 then uc2 t.tier.e/8*gift else 0)+
   (if t.tier.e=14∧gift≠0 then (1:ℝ)/8*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc t.tier.e*t.tier.G+
   ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+ucL D T≤1476660:=by exact_mod_cast hs
  intro w ht z η wh budget
  by_cases he:t.tier.e=13
  ·rw[if_pos (Or.inl he: t.tier.e=13∨t.tier.e=14),if_neg (show t.tier.e≠14 by omega),add_zero]
   apply t.line70 sd (Or.inl he) gift budget valid (by unfold need60;linarith only[hn]) (by unfold need60;linarith) width hht
   unfold budget
   simpa only [if_pos he,if_neg (show t.tier.e≠14 by omega),zero_mul,add_zero,sub_zero] using t.uC93 NL sd he (top he) f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
  have pay:(∑x∈places t.W,t.net68 x)+(∑x∈places t.W,t.home71 x)≤budget:=by
   unfold budget
   simpa only [if_neg he,add_zero] using t.uC94 NL sd f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
  by_cases q:t.tier.e=14
  ·rw[if_pos (Or.inr q:t.tier.e=13∨t.tier.e=14)]
   apply t.line70 sd (Or.inr q) gift _ valid (by unfold need60;linarith only[hn]) (by unfold need60;linarith) width hht
   simp only [home71,if_pos q] at pay
   have p:=t.uBEq (budget-∑x∈places t.W,t.home70 x) (le_sub_iff_add_le.mpr pay)
   linarith only[p]
  rw[if_neg (show ¬(t.tier.e=13∨t.tier.e=14) by omega),sub_zero,
    if_neg (show ¬(t.tier.e=14∧gift≠0) from fun z=>q z.1),add_zero]
  apply t.line60 (need60 D T ℓ) (budget+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317) else 0)) (by unfold need60;linarith only[hn])
    (by unfold need60;linarith) (t.uAl0 sd) width hht
  apply t.uBEq budget
  simpa [home71,q] using pay
include NL sd in
private theorem uAgyUnit76 (eq:t.tier.e=14) (gift:ℝ) (valid:t.Gift70 ℓ gift)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤10665) (hht:H₀≤4587680) (hs:ℓ+ucL D T≤1476660):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=ueJ t.tier.e
  let η:ℝ:=ue3 t.tier.e
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:=unitBudget76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
   ix (uhK D ix) (ucL D T) (denominator (D.gj 2)).natDegree
   (EuclideanDomain.gcd T (D.gj 0)).natDegree
  6*z*(ht+4*width'+η*(1476660-(ℓ:ℝ)-ucL D T))-3*z^2*(w+2*width')≤
   budget+((t.tier.J:ℝ)-14*(W₀:ℕ))/(500/2317)-uc2 t.tier.e/8*gift+
   (if t.tier.e=14∧gift≠0 then (1:ℝ)/8*D.n0 else 0)-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc t.tier.e*t.tier.G+
   ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+ucL D T≤1476660:=by exact_mod_cast hs
  intro w ht z η wh budget
  have pay:(∑x∈places t.W,t.net68 x)+(∑x∈places t.W,t.home70 x)≤budget:=by
   unfold budget unitBudget76
   simpa only[home71,if_pos eq] using t.uC94Unit76 NL sd eq f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
  apply t.line70 sd (Or.inr eq) gift _ valid (by unfold need60;linarith only[hn]) (by unfold need60;linarith) width hht
  have p:=t.uBEq (budget-∑x∈places t.W,t.home70 x) (le_sub_iff_add_le.mpr pay)
  rw[if_pos eq] at p
  linarith only[p]


include NL sd in
private theorem uAgyUnit13 (eq:t.tier.e=13) (top:μ (D.gj 2)∣A.coeff 13) (gift:ℝ) (valid:t.Gift70 ℓ gift)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (width:b+T.natDegree≤10665) (hht:H₀≤4587680) (hs:ℓ+ucL D T≤1476660):
  let w:ℝ:=W₀
  let ht:ℝ:=H₀
  let z:ℝ:=ueJ 13
  let η:ℝ:=ue3 13
  let width':ℝ:=(b:ℝ)+T.natDegree
  let budget:=unitBudget13 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree
   ix (uhK D ix) (ucL D T) (denominator (D.gj 2)).natDegree
   (tags47 D).card (EuclideanDomain.gcd T (D.gj 0)).natDegree
  6*z*(ht+4*width'+η*(1476660-(ℓ:ℝ)-ucL D T))-3*z^2*(w+2*width')≤
   budget-uc2 13/8*gift-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
   uhc 13*t.tier.G+
   (13*ht+4*t.tier.J-4*13*w)+70+(t.tier.G:ℝ)/100000:=by
  have hn:(ℓ:ℝ)+ucL D T≤1476660:=by exact_mod_cast hs
  intro w ht z η wh budget
  have v:=t.uC93Unit76 NL sd eq top f fc tp jet nodes rn un ur rt cp d H M aux tp.clear
  have pay:(∑x∈places t.W,t.uk6 x)+(∑x∈places t.W,t.home70 x)≤budget:=by
   unfold budget unitBudget13
   simp only[eq,if_pos,show ¬(13:ℕ)=14 by decide,if_neg,if_false,Nat.cast_ofNat,
    show tag60 13=0 by norm_num[tag60],show uiI 13=2721/100 by norm_num[uiI],zero_mul,zero_add,add_zero] at v
   linarith only[v]
  have bill:=t.line70 sd (Or.inl eq) gift budget valid (by unfold need60;linarith only[hn])
    (by unfold need60;linarith) width hht pay
  simpa only[eq,show (13:ℕ)≠14 by decide,Nat.cast_ofNat,false_and,if_false,add_zero,need60] using bill

end Survey
end ugi
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

section
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open ucH.Push
theorem uCET (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ) (gn:0≤gift)
  (blo:b≤10665) (zm:z≤4965) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:171000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5000) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p13:e=13→32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
    39200*v+31600*u+1200*τ+18200*hG+151200*limit+10050746032+192*gift)
  (p14:e=14→712170*t+754533*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 2813*n) <
    797967*n+966375*v+318375*u+388125*hG+5887350*limit+224603415081+6187*gift)
  (p15:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=ueJ e
  let η:ℝ:=ue3 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 17 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*Twin.unit60 e*i+((if e=14 then ((-211/2):ℝ) else if e=13 then (-165/16) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 429/16 else if e=14 then 7071/100 else 40)*b+
   Twin.unit60 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   tag60 e*tags+(if e=14 then 28 else 37)*v+uiI e*m-(if e=14 then 62*J else if e=13 then (2721/100)*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*width'+η*(1476660-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget+(if e=14 then (j-14*w)/(500/2317) else 0)-(if e=13∨e=14 then uc2 e/8*(gift/20) else 0)+
   (if e=14∧gift≠0 then (1:ℝ)/8*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   uhc e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  interval_cases e
  ·specialize p13 rfl
   norm_num[uc2,ueJ,ue3,Twin.unit60,tag60,uiI,uhc,max_def] at pay
   linarith only[al,p13,gl,jhi,pay]
  ·specialize p14 rfl
   have k:=ge (by decide)
   norm_num[uc2,ueJ,ue3,Twin.unit60,tag60,uiI,uhc,max_def] at pay k
   by_cases zg:gift=0 <;> simp [zg] at pay p14 <;>
    linarith only[al,p14,gl,jhi,pay,pn,gn]
  ·have k:=ge (by decide)
   norm_num[uc2,ueJ,ue3,Twin.unit60,tag60,uiI,uhc,max_def] at pay k
   linarith only[al,p15,k,jhi,pay]
theorem uCEU (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ) (e:ℕ) (ne:e=15)
  (blo:b≤10665) (zm:z≤4965) (ub:u≤b) (pu:0≤u) (hh:0≤hG) (tl:171000≤ t) (pn:0≤ n) (pm:0≤ m) (il:0≤ i) (iu:i≤ 5000) (al:0≤ a) (pJ:0≤ J) (pl:0≤ ℓ) (gl:0≤ G)
  (lo:13≤ e) (hi:e≤ 15) (ge:13< e→ (e:ℝ)*(1048575+i)≤ j)
  (jhi:j+1≤ 2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p15:8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
  (pay:let w:ℝ:=1048575+i
  let ht:ℝ:=4*w+t
  let q:ℝ:=ueJ e
  let η:ℝ:=ue3 e
  let width':ℝ:=(b-limit)+z
  let budget:ℝ:=(if e=13 then 17 else if e=14 then 31 else 55/2)*(u:ℝ)+(if e=14 then 1360/129 else 15)*Twin.unit60 e*i+((if e=14 then ((-211/2):ℝ) else if e=13 then (-165/16) else 3)*z+(if e=14 then (15:ℝ) else if e=13 then 33/2 else 0)*hG)-(if e=13 then 429/16 else if e=14 then 7071/100 else 40)*b+
   Twin.unit60 e*(7*(t:ℝ)-2097166+8*((n:ℝ)+m)-11*v-
      (12*(b:ℝ)+7*u+18*z+18*i+2*a+
       5*hG)-5*J)+
   tag60 e*tags+(if e=14 then 28 else 37)*v+uiI e*m-(if e=14 then 62*J else if e=13 then (2721/100)*J else 0)+
   (if e=13 then (tags+
       n+u+z-τ) else 0)
  6*q*(ht+4*width'+η*(1476660-(ℓ:ℝ)-J))-3*q^2*(w+2*width')≤
   budget+(if e=14 then (j-14*w)/(500/2317) else 0)-(if e=13∨e=14 then uc2 e/8*(gift/20) else 0)+
   (if e=14∧gift≠0 then (1:ℝ)/8*n else 0)-(29-3*(η+3)^2)*(2097152-(n:ℝ)-m)-
   uhc e*G+
   ((e:ℝ)*ht+4*j-4*e*w)+70+(G:ℝ)/100000):False:=by
  subst e
  have k:=ge (by decide)
  norm_num[uc2,ueJ,ue3,Twin.unit60,tag60,uiI,uhc,max_def] at pay k
  linarith only[al,p15,k,jhi,pay]
private theorem uCETUnit76 (t n m v b u z i a J τ ℓ hG limit G j gift:ℝ)
  (gl:0≤G) (ge:14*(1048575+i)≤j)
  (jhi:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p14:1177590*t+1227066*m+5532750*b+2412450*z+1682820*i+3672660*J+7737660*ℓ+(if gift=0 then 0 else 5625*n)<
    1877934*n+1545000*v+390000*u+645000*hG+11774700*limit+510000*a+375281728662+12375*gift)
  (pay:let w:ℝ:=1048575+i
   let ht:ℝ:=4*w+t
   let q:ℝ:=ueJ 14
   let η:ℝ:=ue3 14
   let width':ℝ:=b-limit+z
   6*q*(ht+4*width'+η*(1476660-ℓ-J))-3*q^2*(w+2*width')≤
    unitBudget76 t n m v b u z i a J τ hG+(j-14*w)/(500/2317)-uc2 14/8*(gift/20)+
    (if gift=0 then 0 else (1:ℝ)/8*n)-(29-3*(η+3)^2)*(2097152-n-m)-
    uhc 14*G+(14*ht+4*j-4*14*w)+70+G/100000):False:=by
  by_cases h:gift=0 <;>
   norm_num[h,unitBudget76,ueJ,ue3,uhc,uc2] at pay p14 <;>
   linarith only[gl,jhi,pay,p14]

private theorem uCETUnit13 (t n m v b u z i a J τ tags ℓ hG limit G j gift:ℝ)
  (gl:0≤G)
  (jhi:j+1≤2*G+3*(4*(1048575+i)+t)+(1048575+i))
  (p13:27200*t+2191*n+33643*m+37320*b+7440*z+6800*a+31628*J+1200*tags+98280*ℓ < 43600*v+26000*u+1200*τ+13600*hG+151200*limit+3600*i+8373013232+192*gift)
  (pay:let w:ℝ:=1048575+i
   let ht:ℝ:=4*w+t
   let q:ℝ:=ueJ 13
   let η:ℝ:=ue3 13
   let width':ℝ:=b-limit+z
   6*q*(ht+4*width'+η*(1476660-ℓ-J))-3*q^2*(w+2*width')≤
    unitBudget13 t n m v b u z i a J τ tags hG-uc2 13/8*(gift/20)-
    (29-3*(η+3)^2)*(2097152-n-m)-uhc 13*G+(13*ht+4*j-4*13*w)+70+G/100000):False:=by
  norm_num[unitBudget13,ueJ,ue3,uhc,uc2] at pay
  linarith only[gl,jhi,pay,p13]

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
def uADJ (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
def Gate60 (t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  (27200*t+2191*n+33643*m+37320*b+7440*z+3200*i+31628*J+1200*tags+98280*ℓ <
    43600*v+26000*u+1200*τ+13600*hG+151200*limit+8373013232+192*gift) ∧
  (712170*t+754533*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 2813*n) <
    797967*n+966375*v+318375*u+388125*hG+5887350*limit+224603415081+6187*gift) ∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
def Gate14Unit76 (t n m v b u z i a J τ ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  1177590*t+1227066*m+5532750*b+2412450*z+1682820*i+3672660*J+7737660*ℓ+(if gift=0 then 0 else 5625*n)<
   1877934*n+1545000*v+390000*u+645000*hG+11774700*limit+510000*a+375281728662+12375*gift

def Gate13Unit76 (t n m v b u z i a J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  27200*t+2191*n+33643*m+37320*b+7440*z+6800*a+31628*J+1200*tags+98280*ℓ < 43600*v+26000*u+1200*τ+13600*hG+151200*limit+3600*i+8373013232+192*gift

def Core76 (e t n m v b u z i J τ tags ℓ hG limit:ℕ) (gift:ℕ:=0):Prop:=
  (e=13→(32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
    39200*v+31600*u+1200*τ+18200*hG+151200*limit+10050746032+192*gift)) ∧
  (e=14→(712170*t+754533*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ+(if gift=0 then 0 else 2813*n) <
    797967*n+966375*v+318375*u+388125*hG+5887350*limit+224603415081+6187*gift)) ∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)
def GateMix76 (t n m v b u z i a J τ tags ℓ hG limit k:ℕ):Prop:=
  ((32800*t+8591*n+40043*m+27825*b+3225*z+14400*i+27628*J+1200*tags+98280*ℓ <
    39200*v+31600*u+1200*τ+18200*hG+151200*limit+10050746032) ∨ Gate13Unit76 t n m v b u z i a J τ tags ℓ hG limit) ∧
  ((712170*t+754533*m+2554875*b+901350*z+524160*i+1748205*J+3868830*ℓ <
    797967*n+878625*v+318375*u+388125*hG+5887350*k+224603415081) ∨ Gate14Unit76 t n m v b u z i a J τ ℓ hG k) ∧
  (8393997*t+10986960*m+22401280*b+20201280*z+8988642*i+25312320*J+34312320*ℓ <
    3013040*n+12400000*v+7100000*u+9000000*hG+52001280*limit+2837154453969)

end
section
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace ugi
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix limit ℓ:ℕ} {a A:BiPoly L}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open ube uhr LinearJet.Pencil.Reduced.uez
variable {s:ubh D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 1100000
variable (t:Survey D T ix (r.natDegree-limit) dL a A)
include NL in
theorem uDbR {gift:ℕ} (eq:t.tier.e=15) (paid:t.Gift70 ℓ ((gift:ℝ)/20)) (sd:Joined60 D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+ucL D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:uADJ (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (ucL D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤10665:=by have:=fund.mix;omega
  have h:H₀≤4587680:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.uAgy NL sd _ paid top f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
  have p15:=gate
  apply uCEU (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (ucL D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e eq
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ pay
  ·have bd:=fund.blo
   exact_mod_cast (show r.natDegree≤10665 by omega)
  ·have zd:=fund.zlo
   exact_mod_cast (show T.natDegree≤4965 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
  ·exact_mod_cast fund.tlo
  ·exact_mod_cast fund.ilo.trans (by decide:4845≤5000)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  exact_mod_cast p15
include NL in
theorem uAl7Core76 {gift:ℕ} (paid:t.Gift70 ℓ ((gift:ℝ)/20)) (sd:Joined60 D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+ucL D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:Core76 t.tier.e (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (ucL D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤10665:=by have:=fund.mix;omega
  have h:H₀≤4587680:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.uAgy NL sd _ paid top f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  simp only[ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
  obtain ⟨p13,p14,p15⟩:=gate
  apply uCET (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (ucL D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift t.tier.e (Nat.cast_nonneg _)
    _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t.tier.low t.tier.high _ _ _ _ _ pay
  ·have bd:=fund.blo
   exact_mod_cast (show r.natDegree≤10665 by omega)
  ·have zd:=fund.zlo
   exact_mod_cast (show T.natDegree≤4965 by omega)
  ·exact_mod_cast natDegree_le_of_dvd sd.uv68 rn
  ·exact_mod_cast fund.tlo
  ·exact_mod_cast fund.ilo.trans (by decide:4845≤5000)
  ·intro he;exact_mod_cast t.tier.lower he
  ·exact_mod_cast t.tier.le
  ·intro hh;exact_mod_cast p13 hh
  ·intro hh;specialize p14 hh
   by_cases zg:gift=0 <;> simp only[zg,Nat.cast_eq_zero,if_pos,if_neg] at p14 ⊢ <;> exact_mod_cast p14
  exact_mod_cast p15
include NL in
theorem uAl7Unit76 {gift:ℕ} (e:t.tier.e=14) (paid:t.Gift70 ℓ ((gift:ℝ)/20)) (sd:Joined60 D T r U ℓ t.P t.Q)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+ucL D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:Gate14Unit76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (ucL D T)
    (denominator (D.gj 2)).natDegree ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤10665:=by have:=fund.mix;omega
  have h:H₀≤4587680:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.uAgyUnit76 NL sd e _ paid f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  simp only[e,true_and,ne_eq,div_eq_zero_iff,show (20:ℝ)≠0 by norm_num,or_false] at pay
  apply uCETUnit76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (ucL D T) (denominator (D.gj 2)).natDegree ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift
    (Nat.cast_nonneg _) _ _ _ _
  ·have lo:=t.tier.lower (by omega)
   rw[e] at lo
   exact_mod_cast lo
  ·exact_mod_cast t.tier.le
  ·unfold Gate14Unit76 at gate
   by_cases zg:gift=0 <;>simp only[zg,Nat.cast_eq_zero,if_pos,if_neg] at gate ⊢ <;>exact_mod_cast gate
  have cond:((if (gift:ℝ)≠0 then (1:ℝ)/8*D.n0 else 0))=
      (if (gift:ℝ)=0 then 0 else (1:ℝ)/8*D.n0) :=by
   by_cases h:(gift:ℝ)=0
   ·rw[if_neg (not_not_intro h),if_pos h]
   ·rw[if_pos h,if_neg h]
  rw[cond] at pay
  exact pay

include NL in
theorem uAl7Unit13 {gift:ℕ} (e:t.tier.e=13) (top:μ (D.gj 2)∣A.coeff 13) (paid:t.Gift70 ℓ ((gift:ℝ)/20)) (sd:Joined60 D T r U ℓ t.P t.Q)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+ucL D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:Gate13Unit76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (ucL D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  have w:r.natDegree-limit+T.natDegree≤10665:=by have:=fund.mix;omega
  have h:H₀≤4587680:=by have:=fund.thi;have:=fund.ilo;omega
  have pay:=t.uAgyUnit13 NL sd e top _ paid f fc tp jet nodes rn un ur rt cp d H M aux w h j
  rw[Nat.cast_sub db] at pay
  push_cast at pay
  apply uCETUnit13 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix)
    (ucL D T) (denominator (D.gj 2)).natDegree (tags47 D).card ℓ
    (EuclideanDomain.gcd T (D.gj 0)).natDegree limit t.tier.G t.tier.J gift (Nat.cast_nonneg _) _ _ pay
  ·exact_mod_cast t.tier.le
  unfold Gate13Unit76 at gate
  exact_mod_cast gate

include NL in
theorem uAl7 {gift:ℕ} (paid:t.Gift70 ℓ ((gift:ℝ)/20)) (sd:Joined60 D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+ucL D T≤1476660)
  (db:limit≤r.natDegree)
  (gate:Gate60 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (ucL D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit gift):False:=by
  apply t.uAl7Core76 NL paid sd top f fc tp jet nodes rn un ur rt cp d H M aux fund j db
  refine ⟨?_,fun _=>gate.2.1,gate.2.2⟩
  intro he
  exfalso
  apply t.uAl7Unit13 NL he (top he) paid sd f fc tp jet nodes rn un ur rt cp d H M aux fund j db
  have giftgate77:=gate.1
  unfold Gate13Unit76
  have le:uhK D ix ≤ ix:=min_le_left _ _
  clear * - giftgate77 le
  as_aux_lemma => omega
private theorem zeroGiftGate76 (u v n:ℕ) (h:u<v):
  u+(if (0:ℕ)=0 then 0 else 2813*n)<v+6187*0:=by
 simpa only [if_true, Nat.mul_zero, Nat.add_zero] using h

include NL in
theorem uMixed76 (sd:Joined60 D T r U ℓ t.P t.Q)
  (top:t.tier.e=13→μ (D.gj 2)∣A.coeff 13)
  (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D T) (jet:Jet50 D T)
  (nodes:∀i:I,D.k i=1→ T.eval (BinaryIRSProfile.domain i)=0→ Nonempty (Node50 D T (X-C (BinaryIRSProfile.domain i))))
  (rn:r≠0) (un:U≠0) (ur:U∣r^98000) (rt:IsCoprime r T) (cp:IsCoprime r (loc (ugY D)))
  (d:r^12*U^7∣f.E*f.C0^2) (H:uj3 D ix) (M:uro D ix)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (fund:uol (cost D) r.natDegree T.natDegree ix)
  (j:ℓ+ucL D T≤1476660)
  (k:ℕ) (lk:limit≤k) (kr:k≤r.natDegree)
  (short:t.tier.e=14→∀i,(t.Q i).natDegree≤r.natDegree-k+T.natDegree)
  (gate:GateMix76 (cost D) D.n0 D.n1 D.n3 r.natDegree U.natDegree T.natDegree ix (uhK D ix) (ucL D T)
    (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (EuclideanDomain.gcd T (D.gj 0)).natDegree limit k):False:=by
  obtain ⟨g13,g14,g15⟩:=gate
  let r₀:=if t.tier.e=14 then k else limit
  have paid:t.Gift70 ℓ (((0:ℕ):ℝ)/20):=.inl (by norm_num)
  have rk:r₀≤r.natDegree:=by unfold r₀;split<;>omega
  have qd(i:↥t.labels):(t.Q i).natDegree≤r.natDegree-r₀+T.natDegree:=by
   unfold r₀
   split_ifs with he
   ·exact short he i
   exact t.qd i
  let t':Survey D T ix (r.natDegree-r₀) dL a A:={t with qd:=qd}
  have x13:t.tier.e=13→(32800*(cost D)+8591*D.n0+40043*D.n1+27825*r.natDegree+3225*T.natDegree+14400*ix+27628*(ucL D T)+1200*(tags47 D).card+98280*ℓ <
    39200*D.n3+31600*U.natDegree+1200*(denominator (D.gj 2)).natDegree+18200*(EuclideanDomain.gcd T (D.gj 0)).natDegree+151200*limit+10050746032):=by
   intro he
   rcases g13 with v|v
   ·exact v
   exact (t.uAl7Unit13 (gift:=0) NL he (top he) paid sd f fc tp jet nodes rn un ur rt cp d H M aux fund j (lk.trans kr) v).elim
  have x14:t.tier.e=14→(712170*(cost D)+754533*D.n1+2554875*r.natDegree+901350*T.natDegree+524160*ix+1748205*(ucL D T)+3868830*ℓ <
    797967*D.n0+966375*D.n3+318375*U.natDegree+388125*(EuclideanDomain.gcd T (D.gj 0)).natDegree+5887350*k+224603415081):=by
   intro he
   rcases g14 with v|v
   ·clear * - v;omega
   have eq:r₀=k:=by simp[r₀,he]
   rw[←eq] at v
   exact (t'.uAl7Unit76 (gift:=0) NL he paid sd f fc tp jet nodes rn un ur rt cp d H M aux fund j rk v).elim
  apply t'.uAl7Core76 (gift:=0) NL paid sd top f fc tp jet nodes rn un ur rt cp d H M aux fund j rk
  refine ⟨?_,?_,?_⟩
  ·change t.tier.e=13→_
   intro he
   simpa only[show r₀=limit by unfold r₀;split<;>omega,mul_zero,add_zero] using x13 he
  ·change t.tier.e=14→_
   intro he
   have eq:r₀=k:=if_pos he
   rw[eq]
   exact zeroGiftGate76 _ _ _ (x14 he)
  have hl:limit≤r₀:=by unfold r₀;split<;>omega
  clear * - hl g15
  omega
end Survey
end ugi
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFlexSolve60

section UnitPlainBase60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 350000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
theorem uDHz {a b c p q w:ℕ} (lo:5242875≤w+1)
 (ea:a≤c) (eb:b≤c+2*1048575) (ec:c=w+1-5242875)
 (ep:p≤w-2*1048575) (eq:q≤w-4*1048575):
 (a+4*0+5242874≤w)∧(b+2*0+2+5242874≤2097152+w)∧
 (p+2*1048575+0≤w)∧(q+4*1048575+3*0≤w)∧
 (p+2*(1048575+0)+a+4*(1048575+0)+1048575≤2*w+1)∧
 q+4*(1048575+0)+a+4*(1048575+0)+1048575+0≤2*w+1:=by omega
theorem uAXw (D:ubN):uj3 D 0∧uro D 0:=by
 have h (j:Fin 3):(Mi D j).natDegree=2*(D.Pj j).natDegree:=by
  rw[Mi,natDegree_comp,natDegree_pow,natDegree_X,mul_one,mul_comm]
 have p:(Mi D 1).natDegree≤D.W_F-2*1048575:=by
  rw[h]
  exact D.ulA 1
 have q:(Mi D 2).natDegree≤D.W_F-4*1048575:=by
  rw[h]
  exact D.ulA 2
 obtain ⟨a,b,c,d,e,f⟩:=uDHz (a:=(D.gj 2).natDegree) (c:=cost D)
  (b:=(D.gj 1).natDegree) D.hWF_lo (degABC D).1 (degABC D).2.1 rfl p q
 have sl:uhK D 0=0:=Nat.min_eq_left (Nat.zero_le _)
 exact ⟨⟨a,b,c,d,Or.inl rfl⟩,e,by rw[sl];exact f⟩
theorem uAnE (D:ubN):uh7 D 1∧Jet50 D 1:=by
 refine ⟨⟨one_ne_zero,?_,by simp⟩,?_⟩
 ·refine ⟨by simp,by simp,D.gj 2,D.gj 1,?_⟩
  simp
 exact ⟨D.gj 2,D.gj 1,Mi D 1,Mi D 2,1,1,by simp[isCoprime_one_left]⟩
theorem u9D (D:ubN):ucL D 1=0:=by
 have:=ulf D (t:=1) one_ne_zero
 simpa using this
variable {P:K→ K[X]} {U:Finset K}
include N in
theorem uAl5 {p:K[X]}
 (graph:D.f0.eval p=D.f1.eval p*p.derivative∧D.f1.eval p≠0):
 E(φ p) D.f0=E(φ p) D.f1*d.d1 (φ p)∧E(φ p) D.f1≠0:=by
 have e (A:BiPoly K):E(φ p) A=φ (A.eval p):=eval₂_hom φ p
 rw[e,e,graph.1,map_mul,N.map1,hasseDeriv_one]
 exact ⟨rfl,(_root_.map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr graph.2⟩
theorem uBV3 (D:ubN) (p:K[X]) (pd:p.natDegree≤1048575):
 (liftH D p 1).natDegree≤4*1048575+cost D:=by
 obtain ⟨a,b,c⟩:=degABC D
 rw[show wY=1048575 from rfl] at b c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=p^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=p^2)
 rw[natDegree_pow] at m1 m2
 simp only[liftH,one_pow,mul_one]
 exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainBase60

section UnitPlainRecover60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {I₀ I₁ J₀ J₁:Type}
include N NL in
theorem plan60 (D:ubN) (tag:K→ RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→ K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (h' f':BiPoly L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (F:Planting L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (S₀ T:ℕ) (st:4*T≤ S₀)
  (offer:uADR (cost D) (1:K[X]).natDegree
   (1:K[X]).natDegree 0 δ S₀ T (F.cost+R.cost) 0)
  (ok:
     ∀y∈U,uAEm F R D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,p₁,rk⟩:=offer
  let m:K[X]:=1
  have md:m.natDegree≤(1:K[X]).natDegree:=le_rfl
  have tt (y:K) (hy:y∈U):Nonempty (Travel51 d D.f1 D.f0 1 m 1 (tag y)
    ((1:K[X]).natDegree+(1:K[X]).natDegree)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0)
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+(4*1048575+cost D+4*(1:K[X]).natDegree))
    (1048575+(1:K[X]).natDegree+2*(1:K[X]).natDegree+0+3*(4*1048575+cost D+4*(1:K[X]).natDegree)-2)):=by
   have eq:φ (A y)=φ 1*tag y:=by rw[map_one,one_mul,ae y hy]
   simp only[natDegree_one,add_zero,mul_zero]
   exact travel N (u2T D) (A y) 1 1 m (liftH D (A y) 1) _ (dy y hy).1 eq
    (by simpa only [map_one,one_pow,one_mul] using (hom51 D _ _ _ eq).1) one_ne_zero (one_dvd _) 0 1048575
    (4*1048575+cost D) natDegree_one.le (ad _ hy) (by simpa using ad y hy)
    (by simp[m]) (uBV3 D _ (ad _ hy))
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+0) (4*1048575+cost D)
     (1:K[X]).natDegree (1:K[X]).natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a (1:K[X])≠0:=Polynomial.map_ne_zero (one_ne_zero: (1:K[X])≠0)
  obtain ⟨W,wd,valid⟩:=(uBEl NL span view F R (1:K[X]) m).add (Layout.pad68 Q tn mm ce mc (pc.trans (by decide)))
  have td:(a (1:K[X])).natDegree=(1:K[X]).natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.projSub W
  have le:finrank L W≤ finrank K V:=Q.uBCM W
  rw[Layout.dim] at wd
  have rank:11*k< finrank K V:=by omega
  refine uCSA N D tag Q m V U dy many kp ?_ rank ce mc pc
  intro _ y hy
  obtain ⟨tr⟩:=tt y hy
  have trav:Travel51 d D.f1 D.f0 (1:K[X]) m (1:K[X]) (tag y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:u7E D.f1 D.f0 (tag y) dL:=by
   unfold u7E
   rw[←urU,←urU,←(uAA6 N NL _).1,←map_mul]
   exact congrArg (liftRat K L) ((dy y hy).1)
  have plan:=ok y hy
  rw[←dd] at plan
  exact pay44 N NL span view F R kp (one_ne_zero: (1:K[X])≠0) rfl trav (md.trans bw) (one_ne_zero: (1:K[X])≠0) (one_ne_zero: (1:K[X])≠0) rfl dy st
   (cut:=0) (by rw[dd];simp) p₀ p₁ plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
include N NL in
theorem uCrV (D:ubN) (tag:K→ RatK)
  (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)∧E(tag y) D.f1≠0) (many:12000<(U.image tag).card)
  (A:K→ K[X]) (ad:∀y∈U,(A y).natDegree≤1048575) (ae:∀y∈U,φ (A y)=tag y)
  (δ:ℕ) (de:δ≤4*0+2) (h' f':BiPoly L)
  (view:
     let a:=mapRingHom (algebraMap K L)
     View (1048575+0) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(1:K[X]).natDegree≤1048575+0)
  (P₀:Planting L I₀ J₀) (P₁:Planting L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (E₀ S₀ T Debt:ℕ)
  (funds:uol (cost D) (1:K[X]).natDegree (1:K[X]).natDegree 0)
  (e:E₀+3*1476660=4*1048575+cost D+64680)
  (s:64455600+8*E₀≤ S₀+Debt) (sd:Debt≤146000)
  (tr:7253940+2*E₀+Debt≤ T+250000) (tmax:T≤12000000)
  (tight:13631475+4*(1:K[X]).natDegree+17*(1:K[X]).natDegree+0+3*cost D+3*δ≤2*T)
  (tax:uol.uABt (cost D) (1:K[X]).natDegree (1:K[X]).natDegree
   0 δ S₀ T E₀ 0 (P₀.cost+R₀.cost) (P₁.cost+R₁.cost))
  (pay₀:
     ∀y∈U,uAEm P₀ R₀ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree S₀ T)
  (pay₁:
     ∀y∈U,uAEm P₁ R₁ D.f1 D.f0 h' f' (1:K[X]) (1:K[X]) (1:K[X]) dL (tag y)
       (1048575+0) ((1:K[X]).natDegree+(1:K[X]).natDegree) (1:K[X]).natDegree (S₀+T-(7253940+2*E₀)) T):
  ∃ V:Finset RatK,V⊆U.image tag∧(U.image tag).card≤V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  rcases funds.offers de e s sd tr tight tax with a|b
  ·exact plan60 N NL D tag U dy many A ad ae δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
  ·exact plan60 N NL D tag U dy many A ad ae δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:ubh D}
local notation "τ" => (fun y:K=>φ (P y))
theorem uBOz (inj:Set.InjOn P U):Set.InjOn τ U:=
 fun _ hu _ hv e=>inj hu hv (IsFractionRing.injective K[X] RatK e)
theorem uBAO (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(uff D (P y) 1 1).card+(ℓ+2401)):
 udI D U P (fun _=>1) 1 1 1 1 0 (loss44 D ℓ 1):=by
 rw[loss44,u9D,add_zero,add_comm 2401]
 exact udI.scalar inj deg graph fits
include N NL in
theorem uAHb
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(uff D (P y) 1 1).card+(ℓ+2401))
 (many:59000000000≤U.card)
 (ok:Ready44 s 1 1 1 0 0 ℓ):
 ∃ V:Finset RatK,V⊆U.image τ∧73000000≤ V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
 have dy (y:K) (hy:y∈U):=uAl5 N (graph y hy)
 have eq (y:K) (_:y∈U):φ (P y)=φ ((1:K[X])*1)*τ y:=by simp
 have a:=uBAO inj deg graph fits
 have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
 obtain ⟨F,T,c₀,f⟩:=uAuy NL N a ct s cap (fun _ _=>isCoprime_one_left) τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=sky44 NL N a (.inl rfl) ct ne τ eq (fun i hi=>(dy i hi).1)
 obtain ⟨W,Z₀,width,sw,nw,tr,zmax,hw,band,pay⟩:=uD1o a ok f top de many
 have m:(W.image τ).card=W.card:=Finset.card_image_of_injOn
    ((uBOz inj).mono (show (↑W:Set K)⊆↑U from sw))
 obtain ⟨e₀,e₁,dl,_⟩:=u6j a ok hw
 have rb:relief78 D 1 1 1 0=bump78 D 1 1 1:=by simp[relief78,bump78]
 rw[←rb] at tr band
 have tax:=tax44 a ok tr hw band de c₀ c₁
 have time:7253940+2*chosenE D+(debt44 D ℓ 1 1 1+width)≤Z₀+250000:=by
  have tm:=And.intro ok.capMass ok.time
  clear * - tm tr e₀ hw band
  unfold debt44
  unfold drag52 at tr band
  omega
 have d₀:=fun (y:K) (hy:y∈W)=>uBi9 a ok f top de (sw hy) (by omega) hw (pay y hy)
 obtain ⟨V,sv,nv,result⟩:=uCrV N NL D τ W (fun y hy=>dy y (sw hy))
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) P (fun j hj=>deg _ (sw hj)) (fun _ _=>rfl)
   δ de h' f' view (by simp) (F false) (F true) (R false) (R true)
   (chosenE D) (uxd D ℓ 1 1 1 0 width) Z₀ (debt44 D ℓ 1 1 1+width)
   ok.funds e₀ ((Nat.le_add_right _ (6*0)).trans_eq e₁.symm) dl time zmax (by
    have tm:=And.intro ok.capMass ok.time
    clear * - tm tr e₀ de
    unfold drag52 at tr
    rw[natDegree_one] at tr tm ⊢
    omega) tax
   (fun y hy=>by simpa only [one_mul,Bool.false_eq_true,ite_false] using d₀ y hy false)
   (fun y hy=>by simpa only [one_mul,ite_true,Nat.mul_zero,Nat.add_zero] using d₀ y hy true)
 have sz:73000000≤ V.card:=(nw.trans_eq m.symm).trans nv
 exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainRecover60

section UnitPlainPrice60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:ubh D}
local notation "τ" => (fun y:K=>φ (P y))
theorem uAnD (D:ubN):(EuclideanDomain.gcd 1 (D.gj 0)).natDegree=0:=by
 have h:=natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left 1 (D.gj 0)) one_ne_zero
 simpa using h
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {ℓ:ℕ} {s:ubh D}
theorem uAi4 (D:ubN):∀i:I,D.k i=1→(1:K[X]).eval (BinaryIRSProfile.domain i)=0→
    Nonempty (Node50 D 1 (X-C (BinaryIRSProfile.domain i))):=by simp
theorem utq (ct:ChartNative47 D) (input:ui1 s) (le:ℓ≤D.n0)
 (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300) {loss:ℕ} (small:loss≤u0P D)
 (δ:ℤ) (pos:0≤δ) (gl:2*(loss:ℤ)≤(D.n0:ℤ)+δ)
 (subloss:4*(ℓ:ℤ)+δ≤D.n0+300)
 (bad66:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤349856128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):
 Ready44 s 1 1 1 0 0 ℓ∧(uu9 (cost D) (ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0) ∧
 Gate60 (cost D) D.n0 D.n1 D.n3 0 0 0 0 0
  (denominator (D.gj 2)).natDegree (tags47 D).card loss 0 0 (160*loss-(160*ℓ+7*D.n0)):=by
 have uju:1000000*(cost D:ℤ)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-
   74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(((tags47 D).card:ℤ)-D.n3)<295823000000:=by
  have tags:(tags47 D).card≤ucu.nativeExceptional D+D.n3:=by
   unfold ucu.nativeExceptional n3
   rw[←urY]
   have sub:tags47 D ⊆ ujU D ∪ Finset.univ.filter (fun i=>3≤D.k i):=by
    intro i hi
    obtain ⟨_,two,ne⟩:=Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    by_cases h:3≤D.k i
    ·exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,ne⟩)
   exact (Finset.card_le_card sub).trans (Finset.card_union_le (ujU D) (Finset.univ.filter (fun i=>3≤D.k i)))
  have h:=D.hWF_lo
  have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at h ⊢;omega
  rw[nc]
  obtain ⟨_,_,neg,_⟩:=input
  by_contra! paid
  apply neg
  unfold ujH
  iterate 9 right
  left
  right
  left
  clear * - paid tags
  omega
 have mu63:=input.mu63
 have high:=input.high49
 obtain ⟨f,fc,_,_,_,_,tail⟩:=input
 obtain ⟨H,M⟩:=uAXw D
 obtain ⟨tp,jet⟩:=uAnE D
 have width:=uA95 (r:=1) (U:=1) f fc tp jet ct (uAi4 D)
   one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have wide:10*(D.n3:ℤ)+(off s).card≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have cap:11*(D.n3:ℤ)≤7*(cost D:ℤ)-2097166+8*((D.n0:ℤ)+D.n1):=by omega
 have lo:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at lo ⊢;omega
 have dg:((denominator (D.gj 2)).natDegree:ℤ)≤cost D:=by
  have e:=LinearJet.Pencil.u7o (D:=D) (T₀:=1) (by simp)
  have:= (degABC D).1
  omega
 obtain ⟨sh,tail⟩:=tail
 rw[←nc] at tail
 have bad:4300000000000+1600000000*δ≤349856128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad66
  split_ifs at bad66 <;> omega
 have base:4300000000000≤349856128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3):=by
  clear * - bad pos
  omega
 have cash:=uDz4 (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card ℓ (off s).card (by clear * - mu63; omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast le) cap wide (by exact_mod_cast half) (by exact_mod_cast quarter) (Int.natCast_nonneg _) (by clear * - tail; omega) dg base
 have blend:=uDKC (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss (off s).card
  mu63 (by exact_mod_cast sh) (ugI.fee78 D)
  (by exact_mod_cast (show ugI.fee78 D ≤ 318981+2*D.n3 from min_le_left _ _))
  (by exact_mod_cast (show ugI.fee78 D ≤ cost D+4*D.n0+2*D.n1 from min_le_right _ _))
  (by clear * - sh;unfold ugI.fee78; omega)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (uAe6 D))) cap wide (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by clear * - tail; omega) dg δ pos gl bad
 have splitLoss:loss=0∨4*loss+cost D≤318981+2*D.n3:=by
  have h:=uCHw D
  unfold cost
  rw[show wY=1048575 from rfl] at h ⊢
  clear * - h small
  omega
 have gate:=uDKE (cost D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree (tags47 D).card loss δ mu63
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (by exact_mod_cast (small.trans (uAe6 D))) cap (by clear * - tail; omega) dg (by clear * - tail;omega) uju (by clear * - sh; omega) (by exact_mod_cast splitLoss) pos gl ((160*loss-(160*ℓ+7*D.n0):ℕ):ℤ) (by omega) (by clear * - quarter;omega) (by clear * - subloss;omega) bad66
 obtain ⟨tlo,thi,res,lim,time⟩:=cash
 refine ⟨⟨le,le_rfl,?_,?_,?_,?_,.inl rfl⟩,?_,?_⟩
 ·rw[natDegree_one]
  exact ⟨by clear * - tlo;omega,by exact_mod_cast thi,by decide,by decide,by decide,by decide,by clear * - tlo;omega⟩
 ·rw[uAnD,natDegree_one,u9D]
  clear * - res
  omega
 ·rw[natDegree_one,u9D];exact_mod_cast lim
 ·rw[natDegree_one,u9D];exact_mod_cast time
 ·obtain ⟨j,price⟩:=u8O (cost D) (ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0 (by simpa only [mul_zero,add_zero,zero_add,sub_zero] using blend)
  exact ⟨by exact_mod_cast j,by simpa only [Int.cast_natCast,Nat.cast_zero,Int.cast_zero,Int.cast_add,Nat.cast_add,Int.cast_mul,Nat.cast_mul,Int.cast_ofNat,Nat.cast_ofNat] using price⟩
 unfold Gate60
 simp only[mul_zero,add_zero]
 obtain ⟨g13,g14,g15⟩:=gate
 refine ⟨by exact_mod_cast g13,?_,by exact_mod_cast g15⟩
 by_cases zg:160*loss-(160*ℓ+7*D.n0)=0 <;>
  simp only[zg,Int.natCast_eq_zero,if_pos,if_neg] at g14 ⊢ <;> exact_mod_cast g14
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainPrice60

section UnitPlainClose60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:ubh D}
local notation "τ" => (fun y:K=>φ (P y))
include N NL in
theorem uCC2 {loss:ℕ} (sloss:loss≤D.n0) (quarter:4*ℓ≤D.n0+300)
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(uff D (P y) 1 1).card+(ℓ+2401))
 (mass:∀y∈U,uzw D (uff D (P y) 1 1))
 (strong:∀y∈U,1476660≤(uff D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+ucL D 1)
 (many:59000000000≤U.card)
 (ok:Ready44 s 1 1 1 0 0 ℓ)
 (t:Twin s) (fc:t.C0.derivative=0)
 (pr:uu9 (cost D) (ugI.fee78 D) (cost D) D.n0 D.n1 D.n3 0 0 0 0 0 loss 0 0):
 ∃ (V:Finset RatK) (A a:BiPoly K) (_:Recovered d D.f1 D.f0 A a 1300 V)
    (k:Survey D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ)),
    Joined60 D 1 1 1 loss k.P k.Q∧k.Gift70 loss ((((160*loss-(160*ℓ+7*D.n0)):ℕ):ℝ) / 20):=by
 obtain ⟨V,sv,num,A,a,recov,ad,bd⟩:=uAHb N NL ct cap inj deg graph fits many ok
 obtain ⟨T,ts,n,tracked⟩:=recov.clean
 have taginj:=uBOz inj
 obtain ⟨Y₀,ys,cy,ys'⟩:=labels taginj (ts.trans sv)
 have large:72000000≤Y₀.card:=by omega
 let R:=fun i:↥Y₀=>μ (P i)
 let S:=fun _:↥Y₀=>μ (1*1:K[X])
 let y:=fun i:↥Y₀=>ψ (R i)/ψ (S i)
 have sn (i:↥Y₀):S i=1:=by simp[S]
 have up (i:↥Y₀):
    y i=liftRat K L (φ (P i)) ∧
    V(y i) (a.map μ)≠0 ∧
    V(y i) (D.f0.map μ)=V(y i) (D.f1.map μ)*dL.d1 (y i) ∧
    V(y i) (A.map μ)=(V(y i) (a.map μ))^2*(V(y i) (D.f1.map μ))^3*dL.d2 (y i):=
   promote (p:=P i) (q:=1*1) N NL (by simp) (by simp) (uAl5 N (graph i (ys i.property))).1
    (tracked _ (ys' i i.property))
 have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
 have gn:a.map μ≠0:=fun z=>recov.jet.gn (Polynomial.map_injective μ mi (by rwa [Polynomial.map_zero]))
 have tu:=ok.funds.thi
 obtain ⟨c⟩:=tier_of gn (natDegree_map_le.trans ad) (natDegree_map_le.trans bd)
   (show 1048575≤1048575+0 from le_rfl)
   (show cost D+2≤374002 from Nat.add_le_add_right tu 2)
 have qn (i:↥Y₀):S i≠0:=by rw[sn i];exact one_ne_zero
 have cp (i:↥Y₀):IsCoprime (R i) (S i):=by rw[sn i];exact isCoprime_one_right
 have pd (i:↥Y₀):(R i).natDegree≤1048575+0+(S i).natDegree:=
   ((natDegree_map_le (f:=ι)).trans (deg i (ys i.property))).trans (Nat.le_add_right _ _)
 have sep:Function.Injective y:=by
   intro i j e
   rw[(up i).1,(up j).1] at e
   exact Subtype.ext (taginj (ys i.property) (ys j.property) ((liftRat K L).injective e))
 have sh:=c.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 obtain ⟨H,M⟩:=uAXw D
 obtain ⟨tp,jet⟩:=uAnE D
 have costs:=uAWs (r:=1) (U:=1) ct cap t fc tp jet (uAi4 D)
  one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
 have gr:=uBAO inj deg graph fits
 obtain ⟨h,_⟩:=uAzN (limit:=0) (credit:=cost D) (fee:=ugI.fee78 D) (ℓ:=loss) NL gr ct s cap (fun _ _=>isCoprime_one_left)
    (fun _ _=>le_rfl) ys large (fun j hj=>by
      rw[one_mul]
      obtain ⟨A,sz,gap,inc⟩:=(mass j (ys hj)).2
      have paid:=uAz5 D A sz cap gap
      have part:(∑i∈A,uma D i)≤∑i∈uff D (P j) 1 1,uma D i:=by
       let good:=A.filter fun i=>D.k i≠0
       have eq:(∑i∈good,uma D i)=∑i∈A,uma D i:=by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi outside
        have k:D.k i=0:=by by_contra h;exact outside (Finset.mem_filter.mpr ⟨hi,h⟩)
        simp[uma,k]
       rw[←eq]
       exact Finset.sum_le_sum_of_subset (fun i hi=>inc i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      clear * - paid part
      omega) costs
    (by rw[natDegree_one,u9D,uAnD];exact pr) ok.funds c sh (fun i=>(up i).2.2)
 have ad':=c.gd
 have bd':=c.bd.trans c.high
 rw[h] at ad' bd'
 obtain ⟨v⟩:=vert_of gn (Nat.eq_zero_of_le_zero ad') bd' (show 1048575≤1048575+0 from le_rfl)
    (show cost D≤374002 from tu.trans (by decide))
 have sh':=v.assemble recov.jet.gn recov.rel qn cp pd (fun i=>(up i).2.1) sep
 have e:A.natDegree≤v.e:=(natDegree_map_eq_of_injective mi A).symm.trans_le v.bd
 have rn:=hres44 t ct recov e
 have hc:=(uAaE ct 0).2.2.1
 have fn (i:↥Y₀):Push.form (D.f1.map μ) 4 (R i) (S i)≠0:=by
   have hd:(D.f1.map μ).natDegree=4:=ct.hc
   apply form_nz (qn i) hd.le
   change V(y i) (D.f1.map μ)≠0
   rw[(up i).1,←urU]
   exact (_root_.map_ne_zero _).mpr (uAl5 N (graph i (ys i.property))).2
 have splitT (i:↥Y₀):SplitT (D.f1.map μ) (a.map μ) (μ 1) (S i):=by
   rw[sn i]
   exact ⟨1,one_dvd _,one_ne_zero,isCoprime_one_left,isCoprime_one_left⟩
 have hits (i:↥Y₀):hasHits D 1 (R i) (S i):=by
   exact shrink (c:=1) (q:=1) (B:=1*1) (A:=P i) D (one_mul _).symm (one_mul _).symm
    isCoprime_one_left ((strong i (ys i.property)).trans (Nat.add_le_add_right (Nat.add_le_add_left sloss _) _))
 have j:Joined60 D 1 1 1 loss R S:=by
   have pole:∃G:L[X],G∣μ 1∧G∣μ (EuclideanDomain.gcd 1 (D.gj 0))∧∀i,∃C₀ M:L[X],IsCoprime (μ 1) C₀∧IsCoprime (μ 1) M ∧
      C₀^4*Push.form (D.f1.map μ) 4 (R i) (S i)=(μ 1)^4*G*M:=by
     rw[map_one]
     exact ⟨1,one_dvd _,one_dvd _,fun i=>⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩⟩
   refine ⟨?_,?_,?_,?_,isCoprime_one_left,fun i j=>by rw[map_one];exact one_dvd _,dvd_refl _,pole,fun i=>by rw[map_one];exact one_dvd _⟩
   ·intro i
    have sig:=uBGH (c:=1) (q:=1) (B:=1*1) (A:=P i) (one_mul _).symm (one_mul _).symm
      isCoprime_one_left (strong i (ys i.property))
    simp only[wage,target_eq,u0n]
    exact sig
   ·intro i;rw[map_one];exact isCoprime_one_left
   ·intro i j;rw[map_one];exact one_dvd _
   intro i
   rw[map_one]
   exact ⟨1,Push.form (D.f1.map μ) 4 (R i) (S i),isCoprime_one_left,isCoprime_one_left,by simp⟩
 have sq77:v.e=14→∃Q:L[X],(A.map μ).coeff 14=Q^2:=by
  intro h14
  apply ucH.uco.ufD.root51
  have fd:=(natDegree_map_eq_of_injective mi _).symm.trans_le ct.fc
  have ad:=(natDegree_map_eq_of_injective mi _).symm.trans v.gd
  rw[coeff_map,coe_mapRingHom,derivative_map,ucH.topFlat77 recov.jet D.uhq fd (e.trans h14.le) ad,Polynomial.map_zero]
 let k:Survey D 1 0 ((1:K[X]).natDegree-0) dL (a.map μ) (A.map μ):=⟨Y₀,by omega,R,S,v,⟨sh',ct.hc,hc,rn,fn,Nat.le_add_right _ _⟩,
    (fun i=>by rw[sn i,natDegree_one];exact Nat.zero_le _),fun i=>(up i).2.2,hits,splitT,
    one_ne_zero,ct,cap,sq77⟩
 refine ⟨V,A,a,recov,k,j,?_⟩
 by_cases l:160*loss≤160*ℓ+7*D.n0
 ·exact Or.inl (by rw[Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_div])
 right
 refine ⟨⟨rfl,?_⟩,ℓ,?_,?_⟩
 ·intro n nk i h
  change wage R S (ugi.target D) (idle70 D) (some (point n)) i=1 at h
  have hit:(μ (P i)).eval (point n)=ι (D.y n):=by
   by_contra bad; rw[wage,sn i,ugi.target_eq,eval_one,mul_one] at h;change (if (μ (P i)).eval (point n)=ι (D.y n) then idle70 D (point n) else 0)=1 at h;rw[if_neg bad] at h;exact Nat.zero_ne_one h
  change valueG 1048575 (4*1048575+cost D) 4 (D.f1.map μ) R S (some (point n)) i=0
  have yes:=uCDs ct (P i) (graph i (ys i.property)).1 n nk hit
  simpa only [valueG,Push.up,Push.dn,sn,R] using yes
 ·rw [Nat.cast_sub (by omega)]
  push_cast
  have q:(4:ℝ)*ℓ≤D.n0+300:=by exact_mod_cast quarter
  linarith only[]
 intro i
 have s0:=uCXk (D:=D) (P i) ℓ (fits i (ys i.property))
 change (1476660:ℝ)-ℓ≤∑j:I,((wage R S (ugi.target D) (marksLow D 1) (some (point j)) i:ℝ)+
   (wage R S (ugi.target D) (idle70 D) (some (point j)) i:ℝ))
 simpa only [wage,sn,R] using s0
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3 uc3.ugI
open Push ugi LinearJet.Pencil.Reduced.Equiv
open ube uhr LinearJet.Pencil.Reduced.uez
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace urt
variable {U:Finset K} {P:K→ K[X]} {ℓ:ℕ} {s:ubh D}
local notation "τ" => (fun y:K=>φ (P y))
theorem uBVw {loss:ℕ} (sloss:loss≤u0P D) (δ:ℤ) (pos:0≤δ) (gl:2*(loss:ℤ)≤(D.n0:ℤ)+δ)
 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (fits:∀y∈U,1479061≤(uff D (P y) 1 1).card+(ℓ+2401))
 (mass:∀y∈U,uzw D (uff D (P y) 1 1))
 (strong:∀y∈U,1476660≤(uff D (P y) (1*1) 1 \
  (Finset.univ.filter fun i=>D.k i=0)).card+loss+ucL D 1)
 (many:59000000000≤U.card)
 (input:ui1 s) (le:ℓ≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤D.n0+300)
 (subloss:4*(ℓ:ℤ)+δ≤D.n0+300)
 (bad:((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-δ≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*δ≤349856128000000-1100000000*(cost D:ℤ)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)):False:=by
 obtain ⟨ok,pr,gate⟩:=utq ct input le half quarter sloss δ pos gl subloss bad
 obtain ⟨t,fc,_⟩:=input
 obtain ⟨d,N⟩:=FifthJet.us7 K
 obtain ⟨dL,NL⟩:=FifthJet.us7 L
 obtain ⟨V,A,a,recov,k,sd,gift⟩:=uCC2 N NL (sloss.trans (uAe6 D)) quarter ct cap inj deg graph fits mass strong many ok t fc pr
 obtain ⟨H,M⟩:=uAXw D
 obtain ⟨tp,jet⟩:=uAnE D
 exact k.uAl7 (limit:=0) NL gift sd (fun he=>Survey.uAUd k t recov he)
  t fc tp jet (uAi4 D) one_ne_zero one_ne_zero (one_dvd _) isCoprime_one_left isCoprime_one_left
      (by simp) H M
  ⟨D.gj 2,(one_mul _).symm,isCoprime_one_left⟩ ok.funds
  (by rw[u9D];exact pr.1) (Nat.zero_le _)
  (by rw[natDegree_one,u9D,uAnD];exact gate)
theorem uC88 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
 (input:ui1 s)
 (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
 (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
 (C₀:Finset I) (low:∀i∈C₀,D.k i=0) (le:ℓ≤C₀.card) (subHalf:2*ℓ≤C₀.card) (sm:C₀.card≤D.n0) (half:2*ℓ≤D.n0+2) (quarter:4*ℓ≤C₀.card+300)
 (fits:∀y∈U,1479061≤((uff D (P y) 1 1)\C₀).card+(ℓ+2401))
 (signal:∀y∈U,uzw D (uff D (P y) 1 1))
 (many:59000000000≤U.card):
 349856128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)<((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ (D.n0:ℤ)-((D.n0:ℤ)-C₀.card)≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-C₀.card):=by
 have n:=D.hWF_lo
 have nc:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by unfold cost;rw[show wY=1048575 from rfl] at n ⊢;omega
 rw[←nc]
 -- Keep the count of omitted zero-order sites in the scalar payment.
 let Z₀:Finset I:=Finset.univ.filter fun i=>D.k i=0
 have zc:Z₀.card=D.n0:=by unfold n0; rfl
 have inside:C₀⊆Z₀:=fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,low i hi⟩
 have diff:(Z₀ \ C₀).card=D.n0-C₀.card:=by rw[Finset.card_sdiff_of_subset inside,zc]
 let loss:=min (u0P D) (ℓ+(D.n0-C₀.card))
 have sloss:loss≤u0P D:=min_le_left _ _
 have gl:2*(loss:ℤ)≤(D.n0:ℤ)+((D.n0:ℤ)-C₀.card):=by
  have k:loss≤ℓ+(D.n0-C₀.card):=min_le_right _ _
  clear * - k subHalf sm
  omega
 have improve (y:K) (hy:y∈U):
   1476660≤(uff D (P y) 1 1 \ Z₀).card+loss:=by
  let A:=uff D (P y) 1 1
  have cover:A \ C₀⊆(A \ Z₀)∪(Z₀ \ C₀):=by
   intro i hi
   obtain ⟨ia,ic⟩:=Finset.mem_sdiff.mp hi
   by_cases iz:i∈Z₀
   · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iz,ic⟩)
   exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ia,iz⟩)
  have bound:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw[diff] at bound
  have h:1479061≤(A \ C₀).card+(ℓ+2401):=fits y hy
  have k:1476660≤(A \ Z₀).card+u0P D:=(signal y hy).1
  change 1476660≤(A \ Z₀).card+loss
  unfold loss
  clear * - bound h k
  omega
 exact lt_of_not_ge (uBVw (ℓ:=ℓ) sloss ((D.n0:ℤ)-C₀.card) (by omega) gl ct cap inj deg graph
   (fun i hi=>(fits _ hi).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
   signal (fun y hy=>by rw[one_mul];exact (improve y hy).trans (Nat.le_add_right _ _)) many input (le.trans sm) half (by clear * - sm quarter;omega) (by clear * - quarter;omega))
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainClose60

section UnitLine60
namespace ProximityPrize.SubmissionBinaryLower.ug2
open Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
local notation (priority := high) "X" => Polynomial.X
section
private theorem one_row (W T w i:ℕ) (h:i≤T):
 W*T+w*i*i≤ (W-w*i)*(T-i)+i*(W+w*T):=by
 have a:=Nat.mul_le_mul_right (T-i) (show W≤ W-w*i+w*i by omega)
 have f (u:ℕ):u*(T-i)+u*i=u*T:=by rw[←mul_add,Nat.sub_add_cancel h]
 nlinarith only[a,f W,f (w*i)]
theorem area (W T w d:ℕ) (h:d≤T):
 (d+1)*(6*W*T+w*d*(2*d+1))≤
  6*(∑i∈Finset.range (d+1),(W-w*i)*(T-i))+3*d*(d+1)*(W+w*T):=by
 induction d with
 | zero=>simp;exact le_of_eq (by ring)
 | succ d ih=>
  rw[Finset.sum_range_succ]
  have a:=ih (Nat.le_of_succ_le h)
  have b:=one_row W T w (d+1) h
  nlinarith only[a,b]
theorem columns (b:Box):
 (b.d+1)*(6*(b.W+1)*(b.T+1)+b.w*b.d*(2*b.d+1))≤
  6*Fintype.card (Col b)+3*b.d*(b.d+1)*((b.W+1)+b.w*(b.T+1)):=by
 simp only[Col,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>(b.W+1-b.w*i)*(b.T+1-i))]
 exact area _ _ _ _ (b.h.trans (Nat.le_succ _))
end
section
def scale (a:ℕ):ℕ:=(a+4)/5
theorem scale_lb (a:ℕ):a≤5*scale a:=by unfold scale;omega
theorem scale_bill (a:ℕ) (h:10000≤a∧5∣a):
 2500000*(scale a*(scale a+1))≤100050*a^2:=by
 obtain ⟨ha,k,rfl⟩:=h
 have hs:scale (5*k)=k:=by unfold scale;omega
 rw[hs]
 nlinarith only[ha]
def level (F n j r reg n3:ℕ):ℕ:=
 (10485659389*1000000000000+1000478*F+3108241040000000*n+
  10000123080000000*j+194667960000000*r-
  2196610000000*reg-4682640000000*n3)/1000000000000
def crate (F n j r reg n3:ℕ):Box:=⟨1048575,level F n j r reg n3,20000,362279250,by decide⟩
structure Range (F n j r k reg n3 n1:ℕ):Prop where
 n0:n≤15000
 joint:j≤10000
 motion:r≤k
 extra:k≤10933
 many:reg+n3≤2097152
 joint1:j≤n1
 manyB:2074000≤reg+n3
 defic:level F n j r reg n3+2950*n+10050*(n1-j)≤14100*1476660+303512000
theorem ceiling {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):level F n j r reg n3≤21500000000:=by
 have:=h.defic
 omega
private theorem uAhp (F n j r reg n3:ℕ) (h56:reg+n3≤2097152):
 let L:=level F n j r reg n3
 1000000000000*L+2196610000000*reg+4682640000000*n3 ≤
   10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r ∧
 10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r <
   1000000000000*(L+1)+2196610000000*reg+4682640000000*n3:=by
 dsimp only
 set S:=10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*r
 have hs:2196610000000*reg+4682640000000*n3≤S:=by dsimp only[S];linarith only[h56]
 have eq:S-2196610000000*reg-4682640000000*n3+2196610000000*reg+4682640000000*n3=S:=by
  rw[Nat.sub_sub,add_assoc,Nat.sub_add_cancel hs]
 have hd1:=Nat.div_mul_le_self (S-2196610000000*reg-4682640000000*n3) 1000000000000
 have hd2:=Nat.lt_div_mul_add (a:=S-2196610000000*reg-4682640000000*n3) (b:=1000000000000) (by decide)
 unfold level
 constructor<;>linarith only[eq,hd1,hd2]
/-- The level already controls the number of active sites. -/
theorem uAv2 {F n j r k reg n3 n1:ℕ} (h:Range F n j r k reg n3 n1):
 F≤10660000000000000:=by
 have up:=h.defic
 have many:=h.many
 have lo:=(uAhp F n j r reg n3 many).2
 omega
theorem fieldEnough {F n j r k reg n3 n1 A:ℕ} (h:Range F n j r k reg n3 n1)
 (a:2500000*(6*A)+
    (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*reg+
    (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*n3 ≤
    3*(362279250+1)*100050*F+
    2500000*((3*(362279250+1)*11150*11151-11149*11150*11151)*n+
             (3*(362279250+1)*20000*20001-19999*20000*20001)*j)):
 A+Fintype.card (TriangleW 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575)<
 Fintype.card (Col (crate F n j r reg n3)):=by
 have c:=columns (crate F n j r reg n3)
 simp only[crate] at c ⊢
 have funds:=uAv2 h
 rcases h with ⟨h1,h2,h3,h4,h56,h7,manyB,h9⟩
 obtain ⟨_,hhi⟩:=uAhp F n j r reg n3 h56
 have hcap:1048575*2790≤level F n j r reg n3+362279250*r+20000*k+1:=by linarith only[a,hhi]
 have mw:=u2u 2790 (level F n j r reg n3+362279250*r+20000*k) 1048575 hcap
 linarith only[c,mw,a,hhi,h4,funds,manyB,h1,show r≤10933 by omega,Nat.zero_le n3]
end
end
end ProximityPrize.SubmissionBinaryLower.ug2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucb ubQ ubQ.ub2
open ubw ucZ udR
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:ubN}
set_option maxHeartbeats 2000000
open ubr
def uADW (D:ubN):Prop :=
 349856128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      (4300000000000+(if D.n0≤2000 then 0 else 290000000000))+20000000*(back49 D 1 1 1:ℤ)+1000*udI.Ledger.boost76 D 1 1 1 0 D.n0 8
def Paid60 (D:ubN):Prop := uADW D ∨ uAZQ D
def u9v:Prop :=
 ∀{D:ubN} {s:ubh D},unx s → Paid60 D
def uAQ8 (D:ubN) (c:ℕ):Prop :=
 349856128000000-1100000000*((D.W_F:ℤ)-5242874)-1450000000*D.n0-
    1420000000*D.n1+1329750000*D.n3+17000000*((D.n0:ℤ)+D.n1+D.n3)≤
      ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 ∧ c≤132 then 4400000000000 else 4300000000000):ℤ)+1600000000*((D.n0:ℤ)-c)+20000000*(back49 D 1 1 1:ℤ)
theorem Area.uC80 (ar:Area D) (rt:uADc D) (l c:ℕ) (ps:uADW D ∨ uAQ8 D c) (sm:c≤D.n0) {a:ℤ} {B:ℕ}
  (ticket:u1b a B) (buy:uxU a l c):
  ∃s:ℤ,udI.Ledger.uAWb D (2*(l+2401)) s (B-8151) ∧
   udI.Ledger.rate D 1 1 1 0 (l+2401) s c:=by
 obtain ⟨_,ll,cc,ia⟩:=buy
 have ht:1000*(N47.H D+4*(D.n0+D.n1))+1000*D.n0≤4514520000+2680*(D.n0+D.n1+D.n3):=by
  have lo:=D.hWF_lo
  norm_num[wY] at lo
  unfold N47.H
  obtain ⟨s,t|t⟩:=rt
  ·have few:=t.1.uu3.2.1
   obtain ⟨_,_,_,_,_,_,_,_,_,_,short,_⟩:=t.1
   clear * - lo short few
   omega
  obtain ⟨dt,low⟩:=t.low65
  clear * - lo dt low
  unfold cost at dt low
  rw[show wY=1048575 from rfl] at dt low
  omega
 have hx:uhK D 0=0:=by unfold uhK;omega
 have exc:=ar.exc
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,u5,ka,lv⟩:=
  ticket.2 ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega) (by omega)
 unfold udI.Ledger.uAWb udI.Ledger.bad udI.Ledger.rate
 simp only[hx,natDegree_one]
 have bound:(targets D).card≤N:=by
  have u:(targets D).card≤(regular D).card:=Finset.card_image_le
  have v:=sumsR D
  omega
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,?_,?_,lv⟩,?_⟩
 ·clear * - u3;omega
 ·clear * - u4 u2 ll sm ht;omega
 ·clear * - u5;omega
 obtain ⟨ub,dec⟩:=unitBoost76 D c sm
 rcases ps with ps|ps
 · unfold uADW at ps
   clear * - ps ka sm ia dec ub
   split_ifs at ps ka <;> omega
 unfold uAQ8 at ps
 clear * - ps ka sm ia dec ub cc
 split_ifs at ps ka <;> omega
theorem uAUb (gprice:u9v) {D:ubN} (ct:ChartNative47 D) (cap:∀i,D.k i≤3) (rt:uADc D)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (l:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((uff D (P y) 1 1)\C).card+(l+2401))
  (signal:∀y∈U,uzw D (uff D (P y) 1 1))
  (sm:C.card≤D.n0) (B:ℕ) (ok:uvC l C.card B):
  U.card≤B:=by
 obtain ⟨⟨b₀,leB,a,tk,buy⟩,ofr⟩:=ok
 by_cases special:uAZQ D
 ·obtain ⟨s,q,ok⟩:=uDz6 l C.card special sm (ofr (by have := special.2.1;omega))
  have minB:=tk.1
  exact (uCR8 ct cap U P inj deg graph _ (by omega) C loC fits _ _ q ok sm).trans (by omega)
 have minB:=tk.1
 by_cases many:59000000000≤U.card
 case neg=>omega
 obtain ⟨s,side⟩:=rt
 have pair:Area D∧(uADW D ∨ uAQ8 D C.card):=by
  rcases side with t|t
  ·exact ⟨Area.g47 t.1 t.2,Or.inl ((gprice t).resolve_right special)⟩
  refine ⟨Area.ab47 t,Or.inr ?_⟩
  have qq:=buy.1
  have h:=buy.2.1
  have p:=urt.uC88 (ℓ:=l) ct cap t inj deg graph C loC (by omega) h sm (by omega) (by omega) fits signal many
  unfold uAQ8
  clear * - p
  split_ifs at * <;> omega
 obtain ⟨s',q,b⟩:=pair.1.uC80 ⟨s,side⟩ l C.card pair.2 sm tk buy
 refine le_trans (uCR6 ct cap U P inj deg graph _ C loC fits _ _ q b sm (by omega)) ?_
 omega
theorem uDKA (gprice:u9v):uAom:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5618605:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.ab47 t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.uAak g low (by omega)
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.uAab d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1479061≤((uff d.D (P y) 1 1)\(∅:Finset I)).card+2401:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold ubN.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold ubN.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.u0K⟩
   have h:=ugW.uADp e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆uff d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1476660≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,uzw d.D (uff d.D (P y) 1 1):=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine uAe8 d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact (gap63 y (sub hy)).trans_le (by decide)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=uAUb gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) _ (uAnC (by simp) (by simp) (by simp))
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
end
section
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
section
open ucl
noncomputable def ukt (D:ubN) (r t u:K[X]):ℕ:=
 back49 D r t u+(u.natDegree+9*t.natDegree)
def upa (D:ubN) (r t u:K[X]) (i:ℕ):Prop :=
 Price72 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
   (ukt D r t u) (ukG t) ∧
 ((D.n0:ℚ)+D.n1+D.n3≤24100 ∧ (D.n0:ℚ)+D.n1≤20272 ∧
 ((D.W_F:ℚ)-5242874)+3*((D.n0:ℚ)+D.n1)≤348480 ∧
 3*((D.W_F:ℚ)-5242874)+5*((D.n0:ℚ)+D.n1)+4*i≤1048577)
def uAZI (t n m v db dt du ix back j l g:ℤ):Prop:=
   1400164070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∧
   -1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0
def uAZK (t n m v db dt du ix back j l g:ℤ):Prop:=
   1297420809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∧
   -1792307190523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0
def uAZJ (t n m v db dt du ix back j l g:ℤ):Prop:=
   1400165366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∧
   -1706874633350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0
variable {r t u:K[X]} {i:ℕ}
theorem upa.bounds (ac:upa D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=by
 exact ⟨by exact_mod_cast ac.1.span,by exact_mod_cast ac.1.few⟩
theorem toBoost76 (D:ubN):
 ((udI.Ledger.boost76 D 1 1 1 0 D.n0 8:ℤ):ℚ)=
 unit76 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 (back49 D 1 1 1):=by
 have hz:ucL D 1=0:=by simp[ucL]
 unfold udI.Ledger.boost76
 simp only[if_true,if_false,if_neg (show ¬((8:ℤ)=11 ∧ 42000<udI.Ledger.bad D) by omega),if_pos (show (8:ℤ)=8 from rfl),hz,natDegree_one,unit76]
 rw[Int.cast_max]
 push_cast
 apply congrArg (max (0:ℚ))
 ring
theorem upa.paid (ac:upa D 1 1 1 0):Paid60 D:=by
 have p:=ac.1.unit (by simp) (by simp) (by simp) rfl
 by_cases easy:uwb D≤0
 ·left
  unfold uADW
  unfold uwb at easy
  split <;> omega
 right
 refine ⟨lt_of_not_ge easy,?_⟩
 simp only[ukt,natDegree_one,mul_zero,add_zero,Nat.sub_zero] at p
 rcases p with h|⟨size,lo,hi⟩
 ·exfalso
  apply easy
  unfold uwb
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast;rw[toBoost76]
  linarith only[h]
 unfold uwb
 refine ⟨by exact_mod_cast size,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast;rw[toBoost76]
  linarith only[lo]
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast;rw[toBoost76]
 linarith only[hi]
structure AccountB68 (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZI ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g
theorem AccountB68.bounds (ac:AccountB68 D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
structure AccountG68 (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZK ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g
theorem AccountG68.bounds (ac:AccountG68 D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
structure AccountE68 (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZJ ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g
theorem AccountE68.bounds (ac:AccountE68 D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds

def uAZL (t n m v db dt du ix back j l g:ℤ):Prop:=
   1212568589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 ∧
   -1965415410763392+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j≤0
structure AccountH70 (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZL ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g
theorem AccountH70.bounds (ac:AccountH70 D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
def uAZM (t n m v db dt du ix back j l g:ℤ):Prop:=
   1121378446107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 ∧
   -2055155313892736+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j≤0
structure AccountH71 (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZM ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g
theorem AccountH71.bounds (ac:AccountH71 D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem uCSd (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -2055155313892736+4496461200*t-99921360*back+10070561623*n+21131872160*m+11975527543*v-9020027000*db-8593236960*dt-4396539840*du+9992136000*ix+17754646983*j≤0:=by
 linarith

def uAZO (t n m v db dt du ix back j l g boost:ℤ):Prop:=
   1138420028699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∧
   -1894335171300480+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j≤0
structure AccountH73 (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZO ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g (ukG t)
theorem AccountH73.bounds (ac:AccountH73 D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem uCSf (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (jm:j≤m) (backroom:du+9*dt≤back)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1894335171300480+4438818000*t-98640400*back+9986579475*n+20952717120*m+12034357795*v-8904392360*db-8483074400*dt-4340177600*du+9864040000*ix+17026718795*j≤0:=by
 linarith

def uAZP (t n m v db dt du ix back j l g boost:ℤ):Prop:=
   1158660752809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0 ∧
   -1874208367190016+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j≤0
structure AccountH74 (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZP ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g (ukG t)
theorem AccountH74.bounds (ac:AccountH74 D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem uCSg (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt) (jm:j≤m) (bk:du+9*dt≤back)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1874208367190016+4370947200*t-97132160*back+7401518808*n+20740103560*m+12105231208*v-9538319880*db-8353365760*dt-4273815040*du+9713216000*ix+16160944688*j≤0:=by
 linarith

def uAZP76S (t n m v db dt du ix back j l g boost:ℤ):Prop:=
   1212561666844288-3807119600*t+73710311*n-3814347280*m+4687838871*v-8851636600*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745886689*j-16200000000*l+24000000000*g-104094928*boost<0 ∧
   -1965422333155712+4192880400*t+7873710311*n+20185652720*m+12287838871*v-8851636600*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854113311*j≤0
structure AccountH7476S (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZP76S ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g (ukG t)
theorem AccountH7476S.bounds (ac:AccountH7476S D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem uCSg76S (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1965422333155712+4192880400*t+7873710311*n+20185652720*m+12287838871*v-8851636600*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854113311*j≤0:=by
 linarith

def uAZP76T (t n m v db dt du ix back j l g boost:ℤ):Prop:=
   1297404606696832-4080424400*t+2563082469*n-4675690320*m+4978354989*v-8698989720*db-2103794880*dt+4167526080*du-6968134400*ix-87101680*back-18020494251*j-20736000000*l+30720000000*g-107738992*boost<0 ∧
   -1792323393303168+3919575600*t+5827082469*n+19324309680*m+12578354989*v-8698989720*db-7490744480*dt-3832473920*du+8710168000*ix-87101680*back+10179505749*j≤0
structure AccountH7476T (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZP76T ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g (ukG t)
theorem AccountH7476T.bounds (ac:AccountH7476T D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem uCSg76T (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1792323393303168+3919575600*t+5827082469*n+19324309680*m+12578354989*v-8698989720*db-7490744480*dt-3832473920*du+8710168000*ix-87101680*back+10179505749*j≤0:=by
 linarith

def uAZP76V (t n m v db dt du ix back j l g boost:ℤ):Prop:=
   1212554556110208-3807119600*t+3045495511*n-3814348240*m+4687839791*v-9310778800*db-2808313920*dt+3900294720*du-7454009600*ix-93175120*back-17745903529*j-20952000000*l+31040000000*g-104094928*boost<0 ∧
   -1965429443889792+4192880400*t+6093495511*n+20185651760*m+12287839791*v-9310778800*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854096471*j≤0
structure AccountH7476V (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZP76V ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g (ukG t)
theorem AccountH7476V.bounds (ac:AccountH7476V D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem uCSg76V (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1965429443889792+4192880400*t+6093495511*n+20185651760*m+12287839791*v-9310778800*db-8013060320*dt-4099705280*du+9317512000*ix-93175120*back+13854096471*j≤0:=by
 linarith

def uAZP76W (t n m v db dt du ix back j l g boost:ℤ):Prop:=
   1247151687820544-3919464800*t-82901202*n-4187967640*m+4826499478*v-8614463200*db-2518712960*dt+4010143360*du-7254284800*ix-90678560*back-17857749802*j-16200000000*l+24000000000*g-105592864*boost<0 ∧
   -1842416312179456+4080535200*t+7717098798*n+19812032360*m+12426499478*v-8614463200*db-7798356160*dt-3989856640*du+9067856000*ix-90678560*back+12342250198*j≤0
structure AccountH7476W (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZP76W ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g (ukG t)
theorem AccountH7476W.bounds (ac:AccountH7476W D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem uCSg76W (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1842416312179456+4080535200*t+7717098798*n+19812032360*m+12426499478*v-8614463200*db-7798356160*dt-3989856640*du+9067856000*ix-90678560*back+12342250198*j≤0:=by
 linarith

def uAZN (t n m v db dt du ix back j l g:ℤ):Prop:=
   1328643009190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 ∧
   -1849166910809984+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j≤0
structure AccountH72 (D:ubN) (r t u:K[X]) (i:ℕ):Prop where
 base : upa D r t u i
 work : t≠0 → ∀ l g:ℕ, l≤D.n0 → g≤r.natDegree →
  ¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515 →
  uAZN ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i
    (ukt D r t u) (ucL D t) l g
theorem AccountH72.bounds (ac:AccountH72 D r t u i):
  150*r.natDegree+221*t.natDegree+90*D.n0+183*i≤1640000∧D.n0≤15000:=ac.base.bounds
private theorem uCSe (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (m0:0≤m) (v0:0≤v) (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1849166910809984+3821446800*t-84921040*back+9082024887*n+19023791480*m+12674039447*v-7665929200*db-7303209440*dt-3736525760*du+8492104000*ix+8828588647*j≤0:=by
 linarith

private theorem uCSc (t n m v db dt du ix back j l g:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0)
 (backroom:du+9*dt≤back) (bad:0 < -1965415410763392+4192880400*t-93175120*back+9626905311*n+38273924120*m+12287838271*v-8411034840*db-8013060320*dt-4099705280*du+9317512000*ix-4234141329*j) (ln:0≤l) (gm:g≤db):
 1400164070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0:=by
 linarith only[span,area,low,rg,n0,u0,jt,h,backroom,bad,ln,gm]

private theorem uCSb (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1792307190523008+3919575600*t-87101680*back+9222815149*n+32810605600*m+12578354149*v-7862777960*db-7490744480*dt-3832473920*du+8710168000*ix-3306763251*j≤0:=by
 linarith

private theorem uCSa (t n m v db dt du ix back j:ℚ)
 (span:150*db+221*dt+90*n+183*ix≤1640000)
 (area:n+m+v≤24100) (low:n+m≤20272) (rg:t+3*(n+m)≤348480) (sz:3*t+5*(n+m)+4*ix≤1048577)
 (n0:0≤n) (bb:0≤back) (b0:0≤db) (d0:0≤dt) (u0:0≤du) (j0:0≤j) (jt:j≤dt)
 (h:-1693973929350144+3601720800*t-80038240*back+8753350682*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525441118*j≤0):
 -1706874633350144+3601720800*t-80038240*back+10921074642*n+34526071400*m+12915231162*v-7225152160*db-6883288640*dt-3521682560*du+8003824000*ix-10525546518*j≤0:=by
 linarith

theorem workCast76 (ac:upa D r t u i):
 ((udI.Ledger.boost76 D r t u i D.n0 11:ℤ):ℚ)=work76 ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree i (ukt D r t u) (ucL D t):=by
 have sm:D.n0+D.n1+D.n3≤24100:=by exact_mod_cast ac.2.1
 have ba:udI.Ledger.bad D≤42000:=by unfold udI.Ledger.bad;omega
 unfold udI.Ledger.boost76
 rw[if_neg (show ¬((11:ℤ)=11 ∧ 42000<udI.Ledger.bad D) from fun h=>not_lt_of_ge ba h.2),if_neg (by decide:(11:ℤ)≠8)]
 unfold work76 ukt udI.Ledger.first78 udI.Ledger.second78 udI.Ledger.third78 udI.Ledger.fourth78
 rw[Int.cast_max,Int.cast_max]
 push_cast
 apply congrArg (max (0:ℚ))
 congr 1 <;> first | ring1 | (congr 1 <;> ring)
set_option maxHeartbeats 14000000 in
theorem upa.uDdK (ac:upa D r t u i) (tn:t≠0) (b72:ukG t≤50*udI.Ledger.tCut50 D t) :
 AccountB68 D r t u i ∨ AccountG68 D r t u i ∨ AccountE68 D r t u i ∨ AccountH70 D r t u i ∨ AccountH71 D r t u i ∨ AccountH72 D r t u i ∨ AccountH73 D r t u i ∨ AccountH74 D r t u i ∨ AccountH7476S D r t u i ∨ AccountH7476T D r t u i ∨ AccountH7476V D r t u i ∨ AccountH7476W D r t u i:=by
 have hx0 (l g:ℕ) (no:¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515): -344706128000+1100000*((D.W_F:ℤ)-5242874)+20000*((ukt D r t u:ℤ)+ukG t)+
     3863250*D.n0+1413000*D.n1-1336750*D.n3-8000000*r.natDegree-9680000*t.natDegree-
     1120000*u.natDegree-8400000*i-5519750*ucL D t+udI.Ledger.boost76 D r t u i D.n0 11-8100000*l+12000000*g≤0:=by
  unfold udI.Ledger.uij back49 at no
  clear * - no b72
  unfold ukt back49
  generalize ujD D r (t^2*u)-(u.natDegree+9*t.natDegree)=q1,u.natDegree=q2,t.natDegree=q3,r.natDegree=q4,ucL D t=q5,udI.Ledger.boost76 D r t u i D.n0 11=q6,udI.Ledger.tCut50 D t=q7,ukG t=q8 at no b72 ⊢
  omega
 rcases ac.1.uCDv (ucL D t) (by positivity)
   (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t) with gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate|gate
 ·left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZI
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact p2
 ·right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZK
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSb _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZJ
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSa _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 · have work (l g:ℕ) (lm:l≤D.n0) (gm:g≤r.natDegree)
     (no:¬udI.Ledger.uij D r t u i (2401+l+ucL D t) g 515) :
     1212568589236608-3807119600*((D.W_F:ℚ)-5242874)-93175120*(ukt D r t u:ℚ)-2173094689*(D.n0:ℚ)-3814346440*(D.n1:ℚ)+4687838271*(D.n3:ℚ)-8411034840*(r.natDegree:ℚ)-2808313920*(t.natDegree:ℚ)+3900294720*(u.natDegree:ℚ)-7454009600*(i:ℚ)-17745870769*(ucL D t:ℚ)-12200000000*(l:ℚ)+20840000000*(g:ℚ)<0 ∧
     -1693973929350144+3601720800*((D.W_F:ℚ)-5242874)-80038240*(ukt D r t u:ℚ)+8753350682*(D.n0:ℚ)+34526071400*(D.n1:ℚ)+12915231162*(D.n3:ℚ)-7225152160*(r.natDegree:ℚ)-6883288640*(t.natDegree:ℚ)-3521682560*(u.natDegree:ℚ)+8003824000*(i:ℚ)-10525441118*(ucL D t:ℚ)≤0 := by
    have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
      (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
      (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
    have x:=hx0 l g no
    have h:=Int.cast_le (R:=ℚ) |>.mpr x
    push_cast at h
    rw[workCast76 ac] at h
    exact ⟨gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h,(p h).2⟩
   by_cases fits : (-1965415410763392+4192880400*((D.W_F:ℚ)-5242874)-93175120*(ukt D r t u:ℚ)+9626905311*(D.n0:ℚ)+38273924120*(D.n1:ℚ)+12287838271*(D.n3:ℚ)-8411034840*(r.natDegree:ℚ)-8013060320*(t.natDegree:ℚ)-4099705280*(u.natDegree:ℚ)+9317512000*(i:ℚ)-4234141329*(ucL D t:ℚ) ≤ 0)
   · right; right; right; left
     refine ⟨ac,?_⟩
     intro _ l g lm gm no
     unfold uAZL
     exact ⟨(Int.cast_lt (R:=ℚ)).mp (by push_cast;exact (work l g lm gm no).1),
            (Int.cast_le (R:=ℚ)).mp (by push_cast;exact fits)⟩
   · left
     refine ⟨ac,?_⟩
     intro _ l g lm gm no
     have p2:=(work l g lm gm no).2
     unfold uAZI
     refine ⟨?_,?_⟩
     · apply (Int.cast_lt (R:=ℚ)).mp
       push_cast
       exact uCSc _ _ _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2
         (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
         (by positivity) (by exact_mod_cast ulf D tn) p2
         (by exact_mod_cast (show u.natDegree+9*t.natDegree≤ukt D r t u by unfold ukt;omega))
         (lt_of_not_ge fits) (by positivity) (by exact_mod_cast gm)
     · apply (Int.cast_le (R:=ℚ)).mp
       push_cast
       exact p2
 ·right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZM
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSd _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZN
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSe _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZO
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSf _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by exact_mod_cast (show u.natDegree+9*t.natDegree≤ukt D r t u by unfold ukt;omega)) p2
 ·right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZP
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by exact_mod_cast (show u.natDegree+9*t.natDegree≤ukt D r t u by unfold ukt;omega)) p2
 ·right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZP76S
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg76S _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZP76T
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg76T _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; right; right; right; right; right; left
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZP76V
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg76V _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
 ·right; right; right; right; right; right; right; right; right; right; right
  refine ⟨ac,?_⟩
  intro _ l g lm gm no
  have p:=Price72.work ac.1 (ucL D t) l g (by positivity)
    (by exact_mod_cast ulf D tn) (by exact_mod_cast unK D t)
    (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm)
  have x:=hx0 l g no
  have h:=Int.cast_le (R:=ℚ) |>.mpr x
  push_cast at h
  rw[workCast76 ac] at h
  have p1:=gate l g (by positivity) (by exact_mod_cast lm) (by positivity) (by exact_mod_cast gm) h
  have p2:=(p h).2
  unfold uAZP76W
  refine ⟨?_,?_⟩
  ·apply (Int.cast_lt (R:=ℚ)).mp
   push_cast
   exact p1
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   exact uCSg76W _ _ _ _ _ _ _ _ _ _ ac.1.span ac.2.1 ac.2.2.1 ac.2.2.2.1 ac.2.2.2.2 (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast ulf D tn) p2
end
section
open ug2
section
theorem uBll {w n m v db dt du ix back j l g reg a h q F E:ℕ}
 (ps:uAZI ((w:ℤ)-5242874) n m v db dt du ix back j l g)
 (wf:5242874≤w)
 (shape:reg+n+m+v=2097152)
 (sm:150*db+221*dt+90*n+183*ix≤1640000) (few:n≤15000) (large:2074000≤reg+v)
 (jt:j≤dt) (jm:j≤m) (sl:h≤4*ix) (gg:q≤dt)
 (money:F+20000000*(back-(du+9*dt))+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*(w-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v)
 (earned:10000*(w-1048574+4*(a+dt+ix))+40500*1476660+9500*v ≤
    E+10000*(4*db+du+4*dt+q+h)+40500*(l+j)) (degree:db≤g+a):
 Range F n j db (db+dt+ix) reg v m ∧
 5*level F n j db reg v<E+5*(11150*l+20000*j+2790*g):=by
 obtain ⟨p1,p2⟩:=ps
 have h56:reg+v≤2097152:=by clear * - shape;omega
 obtain ⟨hlo,_⟩:=uAhp F n j db reg v h56
 have hbk:(back:ℤ)-(du:ℤ)-9*(dt:ℤ)≤(back-(du+9*dt):ℕ):=by clear * - back du dt;omega
 have hmon:(F:ℤ)+20000000*((back-(du+9*dt):ℕ):ℤ)+10000^2*(20*db+9*du+19*dt+6*q+9*h)+
    3050000000*n+1420000000*m+2580250000*j+820250000*n ≤
    10000^2*(4*w+5*((w:ℤ)-1048574)-20*1048575+20*ix)+3870250000*2097152+3229750000*v:=by
  have h0:((4*w+5*(w-1048574)-20971500:ℕ):ℤ)=4*w+5*((w:ℤ)-1048574)-20971500:=by clear * - wf;omega
  have h1:=Int.ofNat_le.mpr money
  push_cast at h1
  linarith only[h1,h0]
 have hloZ:(1000000000000:ℤ)*(level F n j db reg v:ℤ)+2196610000000*reg+4682640000000*v ≤
   10485659389*1000000000000+1000478*F+3108241040000000*n+
   10000123080000000*j+194667960000000*db:=by exact_mod_cast hlo
 have hshZ:(reg:ℤ)+n+m+v=2097152:=by exact_mod_cast shape
 refine ⟨⟨few,by clear * - sm jt;omega,by clear * - sm;omega,by clear * - sm;omega,h56,jm,large,?_⟩,?_⟩
 ·have hmZ:((m-j:ℕ):ℤ)=(m:ℤ)-j:=by clear * - jm;omega
  have hq0:(0:ℤ)≤q:=by positivity
  have hh0:(0:ℤ)≤h:=by positivity
  have:(level F n j db reg v:ℤ)+2950*n+10050*((m-j:ℕ):ℤ)≤14100*1476660+303512000:=by
   linarith only[p2,hmon,hbk,hloZ,hshZ,hmZ,hq0,hh0]
  exact_mod_cast this
 ·have hearn:10000*((w:ℤ)-1048574+4*(a+dt+ix))+40500*1476660+9500*v ≤
     E+10000*(4*db+du+4*dt+q+h)+40500*(l+j):=by
   have h0:((w-1048574:ℕ):ℤ)=(w:ℤ)-1048574:=by clear * - wf;omega
   have h1:=Int.ofNat_le.mpr earned
   push_cast at h1
   linarith only[h1,h0]
  have hslZ:(h:ℤ)≤4*ix:=by exact_mod_cast sl
  have hggZ:(q:ℤ)≤dt:=by exact_mod_cast gg
  have hdegZ:(db:ℤ)≤g+a:=by exact_mod_cast degree
  have:5*(level F n j db reg v:ℤ)<E+5*(11150*l+20000*j+2790*g):=by
   linarith only[p1,hmon,hbk,hloZ,hshZ,hearn,hslZ,hggZ,hdegZ]
  exact_mod_cast this
end
noncomputable section
namespace uc7
variable (a:uc7)
def past (k:List L):=a.d.keys.filter fun j=>j.length<k.length ∧
 ∀P:L[X],keyMatches k P→keyMatches j P
def mass60 (k:List L):=scale (a.d.wt k)
def pack60 (y:K):=a.d.keys.filter (a.scored y)
def ugd (y:K):=∑j∈a.pack60 y,a.mass60 j
theorem past_eq {y:K} {k:List L} (h:a.scored y k):
 (a.pack60 y).filter (fun j=>j.length<k.length)=a.past k:=by
 ext i
 simp only[pack60,past,Finset.mem_filter]
 constructor
 ·rintro ⟨⟨hi,_,p⟩,l⟩
  refine ⟨hi,l,?_⟩
  intro s hh j
  let u:Fin k.length:=⟨j.val,j.isLt.trans l⟩
  exact (hh u).trans ((h.2 u).symm.trans (p j))
 rintro ⟨hi,l,hk⟩
 exact ⟨⟨hi,h.1,hk _ h.2⟩,l⟩
theorem past_cnt {i j:K} {k:List L} (hk:k∈a.d.keys) (h:a.scored i k) (g:a.scored j k):
 (a.past k).card+1≤a.cnt i j:=by
 rw[←Finset.card_insert_of_notMem (a:=k) (by simp[past])]
 apply Finset.card_le_card
 apply Finset.insert_subset (Finset.mem_filter.mpr ⟨hk,h,g⟩)
 intro w hw
 obtain ⟨m,_,e⟩:=Finset.mem_filter.mp hw
 exact Finset.mem_filter.mpr ⟨m,⟨h.1,e _ h.2⟩,g.1,e _ g.2⟩
theorem uoA (x:L):a.past [x]=∅:=by
 apply Finset.eq_empty_of_forall_notMem
 intro k h
 obtain ⟨m,e,_⟩:=Finset.mem_filter.mp h
 have:=List.length_pos_iff.mpr (a.d.pos k m)
 change k.length<1 at e
 omega
theorem value_le (y:K):a.credit y≤5*a.ugd y:=by
 rw[points,ugd,pack60,←Finset.sum_filter,Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _=>scale_lb _
theorem zero_value {y:K} (h:a.cnt y y≤0):a.ugd y=0:=by
 have g:a.pack60 y=∅:=by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
  have:=a.past_cnt m s s
  omega
 simp only[ugd,g,Finset.sum_empty]
def uf3 (t:ℕ):=∑j∈a.d.keys,Fintype.card (TriangleT (a.mass60 j) t)
theorem sizeT_one (t:ℕ) {j:List L} (hj:j∈a.d.keys):
 2500000*(6*Fintype.card (TriangleT (a.mass60 j) t))≤3*(t+1)*100050*(a.d.wt j)^2:=by
 have h1:6*Fintype.card (TriangleT (a.mass60 j) t)≤3*(t+1)*(a.mass60 j*(a.mass60 j+1)):=by
  have:=uABs (a.mass60 j) t
  have h0:=Nat.mul_le_mul_left 3 this
  linarith only[h0]
 calc 2500000*(6*Fintype.card (TriangleT (a.mass60 j) t))
     ≤ 2500000*(3*(t+1)*(a.mass60 j*(a.mass60 j+1))):=Nat.mul_le_mul_left _ h1
   _ = 3*(t+1)*(2500000*(a.mass60 j*(a.mass60 j+1))):=by ring
   _ ≤ 3*(t+1)*(100050*(a.d.wt j)^2):=Nat.mul_le_mul_left _ (scale_bill _ (a.d.unit j hj))
   _ = 3*(t+1)*100050*(a.d.wt j)^2:=by ring
theorem sizeT_le (t:ℕ):2500000*(6*a.uf3 t)≤3*(t+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
 exact Finset.sum_le_sum fun j hj=>a.sizeT_one t hj
theorem uDPw {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=70500):
 2500000*(6*a.uf3 362279250)+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)≤
  3*(362279250+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 362279250 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=14100:=by unfold mass60 scale;rw[hw]
 have htri:=uk8 14100 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
theorem uDP4 {k:List L} (hk:k∈a.d.keys) (hw:a.d.wt k=100000):
 2500000*(6*a.uf3 362279250)+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)≤
  3*(362279250+1)*100050*a.d.cost:=by
 unfold uf3 Deck.cost
 rw[←Finset.add_sum_erase _ _ hk,←Finset.add_sum_erase a.d.keys (fun i=>(a.d.wt i)^2) hk]
 have h:=Finset.sum_le_sum (s:=a.d.keys.erase k) (fun i hi=>a.sizeT_one 362279250 (Finset.mem_of_mem_erase hi))
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at h
 have hm:a.mass60 k=20000:=by unfold mass60 scale;rw[hw]
 have htri:=uk8 20000 362279250 (by decide)
 rw[hm,hw]
 linarith only[h,htri]
def ulr (v:Option L) (f g:List L→ L[X]) (k:List L):Center L:=
 ⟨v,f k,g k,(a.past k).card,∑j∈a.past k,a.mass60 j,a.mass60 k⟩
theorem through {b:Box} (v:Option L) (f g:List L→ L[X]) (c:Col b→ L)
 (i:K) (z:L) (P:L[X])
 (ok:∀k∈a.d.keys,Rows (fiber c v z) ((a.ulr v f g k).atZ z)
    (a.past k).card (∑j∈a.past k,a.mass60 j) (a.mass60 k))
 (hit:∀k∈a.d.keys,a.scored i k→(X:L[X])^((a.past k).card+1)∣P-(f k+C z*g k)):
 (X:L[X])^(a.ugd i)∣(fiber c v z).eval P:=by
 apply Order.eval (h:=(a.pack60 i).card)
 apply ug2.path a.mass60 List.length (fun k=>f k+C z*g k) P (fiber c v z) (a.pack60 i)
 ·intro k hk j hj he
  have x:=(Finset.mem_filter.mp hk).2.2
  have y:=(Finset.mem_filter.mp hj).2.2
  refine List.ext_get he ?_
  intro l h g
  exact (x ⟨l,h⟩).symm.trans (y ⟨l,g⟩)
 intro k hk
 obtain ⟨m,s⟩:=Finset.mem_filter.mp hk
 dsimp only
 rw[a.past_eq s]
 exact ⟨ok _ m,hit _ m s⟩
end uc7
namespace udI.Ledger
variable {M:Finset L} {Z₀:Finset I} (b:Ledger U D P S r t u g ix Z₀)
variable (w:Ground M U D P S r t u g)
section
def J60 (D:ubN) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)=0
def uko (D:ubN):Finset I:=
 Finset.univ.filter fun i=> D.k i=3
def ugf (D:ubN) (t:K[X]):Finset I:=
 Finset.univ.filter fun i=> D.k i=1∧t.eval (BinaryIRSProfile.domain i)≠0
theorem uv0 (D:ubN) (t:K[X]):(ugf D t).card+ucL D t=D.n1:=by
 unfold ugf ucL ubN.n1
 have e:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun i=>D.k i=1)
   (fun i=>t.eval (BinaryIRSProfile.domain i)=0)
 simp only[Finset.filter_filter] at e
 rw[add_comm] at e
 exact e
abbrev Rows60 (M:Finset L):Type:=
 (Σ v:places M,(b.d v.val).d.keys) ⊕ (Z₀ ⊕ J60 D t)
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
def usy (M:Finset L):b.Rows60 M→Center L:=
 Sum.elim (fun z=>(b.d z.1.val).ulr z.1.val (f z.1.val) (h z.1.val) z.2.val)
  (Sum.elim (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 11150)
   (fun i=>Mark (x i.val) (ι (u₀ i.val)) (ι (u₁ i.val)) 20000))
theorem uBVR (M:Finset L):
 ug2.billT 362279250 (b.usy f h u₀ u₁ M)=
   (∑v∈places M,(b.d v).uf3 362279250)+
   Z₀.card*Fintype.card (TriangleT 11150 362279250)+
   ucL D t*Fintype.card (TriangleT 20000 362279250):=by
 rw[ug2.billT,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sum_type]
 have h1:∀(x:places M) (y:(b.d x.val).d.keys),(b.usy f h u₀ u₁ M (Sum.inl ⟨x,y⟩)).m=(b.d x.val).mass60 y.val:=fun _ _=>rfl
 have h2:∀(a:Z₀),(b.usy f h u₀ u₁ M (Sum.inr (Sum.inl a))).m=11150:=fun _=>rfl
 have h3:∀(a:J60 D t),(b.usy f h u₀ u₁ M (Sum.inr (Sum.inr a))).m=20000:=fun _=>rfl
 simp_rw[h1,h2,h3]
 rw[Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,Fintype.card_coe,Fintype.card_coe,
   smul_eq_mul,smul_eq_mul,←add_assoc]
 have hJ:(J60 D t).card=ucL D t:=rfl
 rw[hJ]
 have hL:(∑x_1:places M,∑x_2:(b.d x_1.val).d.keys,Fintype.card (TriangleT ((b.d x_1.val).mass60 x_2.val) 362279250))=
   ∑v∈places M,(b.d v).uf3 362279250:=by
  rw[←Finset.sum_coe_sort (places M) (fun v=>(b.d v).uf3 362279250)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort _ (fun k=>Fintype.card (TriangleT ((b.d i.val).mass60 k) 362279250))
 rw[hL]
include w
theorem save60 (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3):
 2500000*(6*(∑v∈places M,(b.d v).uf3 362279250))+
  (3*(362279250+1)*213262500000+2500000*14099*14100*14101)*(regular D).card+
  (3*(362279250+1)*450000000000+2500000*19999*20000*20001)*D.n3 ≤
  3*(362279250+1)*100050*b.funds M:=by
 let Creg:=3*(362279250+1)*213262500000+2500000*14099*14100*14101
 let C3:=3*(362279250+1)*450000000000+2500000*19999*20000*20001
 let R:=(regular D).image (fun i=>some (x i))
 let R3:=(uko D).image (fun i=>some (x i))
 have subR:R⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have subR3:R3⊆places M:=by
  intro v hv
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 have disj:Disjoint R R3:=by
  refine Finset.disjoint_left.mpr fun v hv1 hv2=>?_
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv1
  obtain ⟨j,hj,he⟩:=Finset.mem_image.mp hv2
  have:=x_inj (Option.some.inj he)
  subst j
  have h2:=(Finset.mem_filter.mp hi).2
  have h3:=(Finset.mem_filter.mp hj).2
  omega
 have eqR:R.card=(regular D).card:=Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))
 have h3c:(uko D).card=D.n3:=by unfold uko ubN.n3;apply congrArg Finset.card;ext i;simp only[Finset.mem_filter,Finset.mem_univ,true_and];have:=kcap i;omega
 have eqR3:R3.card=D.n3:=(Finset.card_image_of_injective _ (fun _ _ g=>x_inj (Option.some.inj g))).trans h3c
 have valR:Creg*(regular D).card=∑v∈places M,if v∈R then Creg else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR,Finset.sum_const,eqR,smul_eq_mul,mul_comm]
 have valR3:C3*D.n3=∑v∈places M,if v∈R3 then C3 else 0:=by
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr subR3,Finset.sum_const,eqR3,smul_eq_mul,mul_comm]
 change 2500000*(6*(∑v∈places M,(b.d v).uf3 362279250))+Creg*(regular D).card+C3*D.n3≤_
 rw[funds,valR,valR3,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 by_cases hR:v∈R
 ·have h3:v∉R3:=Finset.disjoint_left.mp disj hR
  simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hR
  obtain ⟨mi,mw,_⟩:=b.mark i hi
  exact (b.d _).uDPw mi mw
 ·by_cases h3:v∈R3
  ·simp only[hR,h3,ite_true,ite_false,Nat.add_zero]
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h3
   have hk3:D.k i=3:=(Finset.mem_filter.mp hi).2
   obtain ⟨mi,mw,_⟩:=(b.mark13 i (cl i (by omega))).1 hk3
   exact (b.d _).uDP4 mi mw
  ·simp only[hR,h3,ite_false,Nat.add_zero]
   exact (b.d _).sizeT_le 362279250
theorem utq (cl:∀i,2≤D.k i→t.eval (BinaryIRSProfile.domain i)≠0) (kcap:∀i,D.k i≤3) (zn:Z₀.card=D.n0)
 (a:Range (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 let B:=crate (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
 ug2.billT B.T (b.usy f h u₀ u₁ M)+
  Fintype.card (TriangleW 2790 (B.W+362279250*r.natDegree+20000*(r.natDegree+t.natDegree+ix)) 1048575)<
  Fintype.card (Col B):=by
 apply fieldEnough a
 dsimp only[crate]
 rw[b.uBVR,zn]
 have sv:=b.save60 w cl kcap
 have htn:=uk8 11150 362279250 (by decide)
 have htj:=uk8 20000 362279250 (by decide)
 have hn:6*(D.n0*Fintype.card (TriangleT 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))=D.n0*(3*11150*(11150+1)*(362279250+1)):=by
  calc 6*(D.n0*Fintype.card (TriangleT 11150 362279250))+D.n0*((11150-1)*11150*(11150+1))
      = D.n0*(6*Fintype.card (TriangleT 11150 362279250)+(11150-1)*11150*(11150+1)):=by ring
    _ = _:=by rw[htn]
 have hj:6*(ucL D t*Fintype.card (TriangleT 20000 362279250))+ucL D t*((20000-1)*20000*(20000+1))=ucL D t*(3*20000*(20000+1)*(362279250+1)):=by
  calc 6*(ucL D t*Fintype.card (TriangleT 20000 362279250))+ucL D t*((20000-1)*20000*(20000+1))
      = ucL D t*(6*Fintype.card (TriangleT 20000 362279250)+(20000-1)*20000*(20000+1)):=by ring
    _ = _:=by rw[htj]
 linarith only[sv,hn,hj]
theorem uCOy
 (m:∀i∈regular D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈regular D):∃j,b.usy f h u₀ u₁ M j=
 Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 14100:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=b.mark i hi
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.mass60,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem uCOq
 (m:∀i∈uko D,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈uko D) (ht:t.eval (BinaryIRSProfile.domain i)≠0):
 ∃j,b.usy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).1 (Finset.mem_filter.mp hi).2
 refine ⟨.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.mass60,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,E,(m i hi).1,(m i hi).2]
 rfl
theorem uCOi
 (m:∀i∈ugf D t,f (some (x i)) [y D i]=C (ι (u₀ i))∧h (some (x i)) [y D i]=C (ι (u₁ i)))
 (i:I) (hi:i∈ugf D t):
 ∃k,4050≤k∧∃j,b.usy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) k:=by
 have mi:some (x i)∈places M:=Finset.mem_insert_of_mem (Finset.mem_image.mpr
  ⟨_,w.grid (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩)
 obtain ⟨h1,ht⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨e,E,_⟩:=(b.mark13 i ht).2 h1
 refine ⟨(b.d (some (x i))).mass60 [y D i],by unfold uc7.mass60 scale;omega,.inl ⟨⟨_,mi⟩,⟨_,e⟩⟩,?_⟩
 simp only[usy,Sum.elim_inl,uc7.ulr,uc7.uoA,
   Finset.card_empty,Finset.sum_empty,(m i hi).1,(m i hi).2]
 rfl
omit w in
theorem uCOa (i:I) (hi:i∈Z₀):
 ∃j,b.usy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 11150:=
 ⟨.inr (.inl ⟨i,hi⟩),rfl⟩
omit w in
theorem uCO6 (i:I) (hi:i∈J60 D t):
 ∃j,b.usy f h u₀ u₁ M j=Mark (x i) (ι (u₀ i)) (ι (u₁ i)) 20000:=
 ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
end
section
def ukJ (T:Finset I) (n:ℕ) (v:L):ℕ:=if v∈T.image x then n else 0
def u5d (T:Finset I) (i:K):Option L→ℕ
 | none=>(b.d none).ugd i
 | some v=>(b.d (some v)).ugd i+ukJ T 11150 v+ukJ (J60 D t) 20000 v
def uks (M:Finset L):= (M.filter (fun v=>(b.d (some v)).d.keys.Nonempty))∪Finset.univ.image x
theorem live60 (T:Finset I) (i:K) (v:L) (hv:v∈M) (h:0<b.u5d T i (some v)):
 v∈b.uks M:=by
 by_contra ne
 have ht:∀i:I,x i≠v:=by
  intro j hj
  exact ne (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hj⟩))
 have d:(b.d (some v)).d.keys=∅:=Finset.not_nonempty_iff_eq_empty.mp (fun hn=>
  ne (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hn⟩)))
 have no (R:Finset I):v∉R.image x:=by
  intro hh
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp hh
  exact ht _ he
 simp[u5d,uc7.ugd,uc7.pack60,d,ukJ,no] at h
theorem uBS8 (M:Finset L)
 (h:Range (b.funds M) D.n0 (ucL D t) r.natDegree
   (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1):
 (b.uks M).card≤200000000:=by
 let A:=M.filter fun v=>(b.d (some v)).d.keys.Nonempty
 have sm:100000000*A.card≤b.funds M:=by
  unfold funds
  rw[split_inf]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A⊆M from Finset.filter_subset _ _))
  rw[mul_comm,←smul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro v hv
  obtain ⟨e,he⟩:=(Finset.mem_filter.mp hv).2
  have l:=((b.d (some v)).d.unit e he).1
  refine le_trans ?_ (Finset.single_le_sum (f:=fun j=>((b.d (some v)).d.wt j)^2)
    (fun _ _=>Nat.zero_le _) he)
  exact Nat.pow_le_pow_left l 2
 have e:=uAv2 h
 have m:=(Finset.card_union_le A (Finset.univ.image x))
 rw[Finset.card_image_of_injective _ x_inj,Finset.card_univ,BinaryIRSProfile.card_index] at m
 change (A∪_).card≤_
 omega
theorem u47 {T:Finset I} (cost:ℕ) (grid:Finset.univ.image x⊆M):
 (∑v∈M,ukJ T cost v)=cost*T.card:=by
 have sub:T.image x⊆M:=(Finset.image_mono x (Finset.subset_univ T)).trans grid
 unfold ukJ
 rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,
  Finset.card_image_of_injective _ x_inj,smul_eq_mul,mul_comm]
include w in
theorem uBjA (T:Finset I) (i:K):
 b.reward M i+5*(11150*T.card+20000*ucL D t)≤
  5*(b.u5d T i none+∑v∈M,b.u5d T i (some v)):=by
 have z:=(Finset.sum_le_sum (s:=places M) fun v _=>(b.d v).value_le i)
 rw[←Finset.mul_sum,split_inf M (fun v=>(b.d v).ugd i)] at z
 change b.reward M i≤_ at z
 simp only[u5d,Finset.sum_add_distrib,u47 _ w.grid]
 change _≤5*((b.d none).ugd i+
   ((∑v∈M,(b.d (some v)).ugd i)+11150*T.card+20000*ucL D t))
 omega
def umM (A:L[X]):Option L→ L[X]
 | none=>reflect 1048575 A
 | some v=>taylor v A
theorem usx {B:Box} {c:Col B→ L} {u₀ u₁:I→ K} {z:L} {A:L[X]} {i:I} {m:ℕ}
 (hit:A.eval (x i)=ι (u₀ i)+z*ι (u₁ i))
 (a:Rows (fiber c (some (x i)) z) ((Mark (x i) (ι (u₀ i)) (ι (u₁ i)) m).atZ z) 0 0 m):
 (X:L[X])^m∣(fiber c (some (x i)) z).eval (taylor (x i) A):=by
 have n:Order (fiber c (some (x i)) z) (taylor (x i) A) 0 0:=fun j=>by simp
 rw[←Nat.zero_add m]
 apply (n.step a ?_).eval
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,taylor_eval,zero_add,hit]
 simp[Center.atZ,Mark]
end
section
def uhC {F:Type} [Field F] (z:K→F) (P:K→ F[X]) (a b c:K):F[X]:=
 C (z b-z a)*P c-C (z c-z a)*P b+C (z c-z b)*P a
theorem uDyy (z:K→ K) (P:K→ K[X]) (a b c:K) (v:Option L):
 umM ((uhC z P a b c).map ι) v=
 uhC (fun i=>ι (z i)) (fun i=>umM ((P i).map ι) v) a b c:=by
 cases v<;>simp only[uhC,umM,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
  map_C,map_sub,map_add,taylor_mul,taylor_C,reflect_add,reflect_sub]
 simp only[←map_sub C,reflect_C_mul]
theorem uDyx (z:K→ L) (P:K→ L[X]) (Q:K→Prop) (n:ℕ) (inj:Function.Injective z)
 (ok:∀a b c,Q a→Q b→Q c→a≠b→(X:L[X])^n∣uhC z P a b c):
 ∃f h:L[X],∀y,Q y→(X:L[X])^n∣P y-(f+C (z y)*h):=by
 by_cases e:∃a b,Q a∧Q b∧a≠b
 ·obtain ⟨a,b,ha,hb,ne⟩:=e
  let d:=z b-z a
  have dn:d≠0:=sub_ne_zero.mpr (fun h=>ne (inj h.symm))
  let h:=C d⁻¹*(P b-P a)
  refine ⟨P a-C (z a)*h,h,?_⟩
  intro c hc
  have eq:C d*(P c-(P a-C (z a)*h+C (z c)*h))=uhC z P a b c:=by
   have he:C d*h=P b-P a:=by unfold h;rw[←mul_assoc,←map_mul,mul_inv_cancel₀ dn,map_one,one_mul]
   unfold uhC
   rw[map_sub,map_sub,map_sub]
   unfold d at he
   rw[map_sub] at he
   linear_combination (C (z a)-C (z c))*he
  have d0:=dvd_mul_of_dvd_right (ok a b c ha hb hc ne) (C d⁻¹)
  rw[←eq,←mul_assoc,←map_mul,inv_mul_cancel₀ dn,map_one,one_mul] at d0
  exact d0
 by_cases m:∃a,Q a
 ·obtain ⟨a,ha⟩:=m
  refine ⟨P a,0,?_⟩
  intro c hc
  have eq:c=a:=by by_contra ne;exact e ⟨c,a,hc,ha,ne⟩
  simp[eq]
 exact ⟨0,0,fun y hy=>False.elim (m ⟨y,hy⟩)⟩
theorem top60 (P:K[X]) (n:ℕ) (a:P≠0→P.natDegree+n≤1048575):
 (X:L[X])^n∣umM (P.map ι) none:=by
 by_cases e:P=0
 ·simp[umM,e]
 have ht:=a e
 rw[umM,X_pow_dvd_iff]
 intro j hj
 rw[coeff_reflect,revAt_le (by omega)]
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_map]
 omega
theorem uCDN (P:K[X]) (n:ℕ) (v:L) (a:P≠0→n≤ord v P):
 (X:L[X])^n∣umM (P.map ι) (some v):=by
 by_cases e:P=0
 ·simp[umM,e]
 exact (uqU _ _ _).mpr ((pow_dvd_pow _ (a e)).trans (pow_rootMultiplicity_dvd _ _))
end
section
variable (f h:Option L→List L→ L[X]) (u₀ u₁:I→ K)
abbrev box60 (M:Finset L):=crate (b.funds M) D.n0 (ucL D t) r.natDegree (regular D).card D.n3
def uAni (M:Finset L) (i:K) (z:L) (A:L[X]):Prop:=
 ∀v∈places M,∀k∈(b.d v).d.keys,(b.d v).scored i k→
 (X:L[X])^(((b.d v).past k).card+1)∣umM A v-(f v k+C z*h v k)
structure Proof60 (M:Finset L) (i:K) (z:L) (A:L[X]) (T:Finset I):Prop where
 matchKey:b.uAni f h M i z A
 sub:T⊆Z₀
 avoid:∀j∈T,D.k j=0∧(b.d (some (x j))).ugd i=0
 both:∀j∈T∪J60 D t,A.eval (x j)=ι (u₀ j)+z*ι (u₁ j)
variable {z:L} {A:L[X]} {T:Finset I} {i:K} {B:Box} {c:Col B→ L}
theorem uBAZ
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 (check:Meets (b.usy f h u₀ u₁ M) c)
 (v:Option L) (hv:v∈places M):
 (X:L[X])^(b.u5d T i v)∣(fiber c v z).eval (umM A v):=by
 have step:(X:L[X])^((b.d v).ugd i)∣(fiber c v z).eval (umM A v):=by
  refine (b.d v).through v (f v) (h v) c i z _ ?_ (p.matchKey v hv)
  intro k hk
  exact check (.inl ⟨⟨v,hv⟩,⟨k,hk⟩⟩) z
 cases v with
 | none=>exact step
 | some v=>
  rw[u5d,ukJ,ukJ]
  split_ifs with ht hj hj
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   obtain ⟨n,hn,he⟩:=Finset.mem_image.mp hj
   have:=x_inj he
   subst n
   have:=(Finset.mem_filter.mp hn).2.1
   rw[(p.avoid _ hm).1] at this
   exact False.elim (Nat.zero_ne_one this)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp ht
   rw[(p.avoid _ hm).2,Nat.zero_add,Nat.add_zero]
   exact usx (p.both _ (Finset.mem_union_left _ hm))
    (check (.inr (.inl ⟨m,p.sub hm⟩)) z)
  ·obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hj
   have dry:=b.dry m (Finset.mem_filter.mp hm).2.2
   have e:(b.d (some (x m))).ugd i=0:=by
    rw[dry]
    exact uc7.blank.zero_value (by rw[uc7.self,ite_eq_right (show ¬uc7.blank.live i from id)])
   rw[e,Nat.zero_add]
   exact usx (p.both _ (Finset.mem_union_right _ hm))
    (check (.inr (.inr ⟨m,hm⟩)) z)
  ·simpa using step
include w in
theorem uDhI (N:Motion L (b.box60 M)) (m:N.m=2790)
 (p:b.Proof60 f h u₀ u₁ M i z A T)
 {c:Col (b.box60 M)→ L}
 (check:Meets (b.usy f h u₀ u₁ M) c) (ok:tests c N.matrix)
 (G:L[X]) (pd:A.natDegree≤1048575) (cut:G∣N.cut z)
 (cu:IsCoprime G N.u) (cv:IsCoprime G N.v) (gap:G∣N.v*A-N.num z)
 (ex:∀x∈b.uks M,IsCoprime (X-C x) G)
 (many:5*(b.box60 M).W<b.reward M i+5*(11150*T.card+20000*ucL D t+2790*G.natDegree)):
 sectionValue c z A=0:=by
 refine vanish N c ok z A G pd cut cu cv gap M (b.u5d T i)
  (fun x hx e=>ex x (b.live60 T i x hx e)) ?_ ?_ ?_
 ·intro x hx
  exact b.uBAZ f h u₀ u₁ p check (some x)
   (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
 ·exact b.uBAZ f h u₀ u₁ p check none (Finset.mem_insert_self _ _)
 have:=b.uBjA w T i
 rw[m]
 omega
end
section
def Room60 (M:Finset L):Prop:=
 Range (b.funds M) D.n0 (ucL D t) r.natDegree (r.natDegree+t.natDegree+ix) (regular D).card D.n3 D.n1
include w in
theorem uAk5 (a:udI D U P S r t u g ix loss) (ct:ChartNative47 D)
 (pay:AccountB68 D r t u ix) (eq:Z₀.card=D.n0) {i:K} (hi:i∈U) (l k:ℕ)
 (lk:l≤D.n0) (kg:k≤r.natDegree) (deg:r.natDegree≤k+(S i).natDegree)
 (ok:1476660≤good D P S t i Z₀+l+ucL D t)
 (no:¬uij D r t u ix (2401+l+ucL D t) k 515):
 b.Room60 M∧5*(b.box60 M).W<b.reward M i+5*(11150*l+20000*ucL D t+2790*k):=by
 have ps:=pay.work a.tn _ _ lk kg no
 have money:=b.left49 w ct
 have er:=(b.right w i hi).1
 have cz:b.charge=0:=by simp[charge,b.cz]
 rw[cz,mul_zero,add_zero,eq] at money
 have wf:5242874≤D.W_F:=by
  have h:=D.hWF_lo
  norm_num[wY] at h
  omega
 have large:2074000≤(regular D).card+D.n3:=by
  have a0:D.n0+D.n1≤20272:=by exact_mod_cast pay.base.2.2.1
  have sz:=sumsR D
  omega
 refine uBll (a:=(S i).natDegree) ps wf (sumsR D) pay.bounds.1 pay.bounds.2 large
  (ulf D a.tn) (unK D t) b.lc (natDegree_le_of_dvd a.gt a.tn) (by unfold ukt;rw[Nat.add_sub_cancel];exact money) ?_ deg
 rw[heightH,cover] at er
 unfold N47.H at er
 clear * - er ok
 omega
end
section
open udo (CapWitness)
open ucb ucV ucT.Weighted BCHKSSubstitutionVanish
open ubx (linePow)
def cap60 (q:ℕ):CapWitness:=
 ⟨true,1102,9424658545,146,118,427967,11382346149,(if q=1 then 20804907542 else 35919731593),0,0⟩
theorem uBkV {W:ℕ} {T z0 z1:Finset I} (v:I→ℕ)
 (disj:Disjoint z0 z1)
 (h:W+2950*z0.card+10050*z1.card≤14100*1476660+303512000)
 (k0:∀i∈z0,11150≤v i) (k1:∀i∈z1,4050≤v i) (k2:∀i:I,i∉z0→i∉z1→14100≤v i):
 (W:ℤ)-(∑i∈T,(v i:ℤ))+2*(7050:ℤ)*((T.card:ℤ)-1476660)≤303512000:=by
 have lb (i:I):14100≤v i+(if i∈z0 then 2950 else 0)+(if i∈z1 then 10050 else 0):=by
  by_cases h0:i∈z0
  ·have h1:i∉z1:=Finset.disjoint_left.mp disj h0
   simp only[h0,h1,ite_true,ite_false];have:=k0 i h0;omega
  ·by_cases h1:i∈z1
   ·simp only[h0,h1,ite_true,ite_false];have:=k1 i h1;omega
   ·simp only[h0,h1,ite_false];have:=k2 i h0 h1;omega
 have hsum:=Finset.sum_le_sum (s:=T) fun i _=>lb i
 simp only[Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at hsum
 have c0:(∑i∈T,if i∈z0 then 2950 else 0)≤2950*z0.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 2950 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 have c1:(∑i∈T,if i∈z1 then 10050 else 0)≤10050*z1.card:=by
  rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left 10050 (Finset.card_le_card fun i hi=>(Finset.mem_filter.mp hi).2)
 rw[←Nat.cast_sum]
 omega
theorem pay60 {u₀ u₁:I→ K} {q:ℕ} (hq:q=1∨q=2)
 {E:Finset K} {P:K→ K[X]} {Az:K→Finset I}
 (ok:b.Room60 M) (z0:Finset I) (z0c:z0.card=D.n0) (disj:Disjoint z0 (ugf D t))
 {Q:K[X][X][X]} (qn:Q≠0) (qd:Q.natDegree≤20000)
 (ht:∀j i,((Q.coeff j).coeff i).natDegree≤q*362279250)
 (wt:ubm Q wY≤(b.box60 M).W)
 (van:∀z∈E,triEval Q z (P z)=0)
 (k0:∀i∈z0,11150≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k1:∀i∈ugf D t,4050≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
 (k2:∀i:I,i∉z0→i∉ugf D t→14100≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)):
 FamilyPayment u₀ u₁ q E P Az (4580000000000000000*q):=by
 have sz:ubm Q wY≤21500000000:=wt.trans (ceiling ok)
 have debt:=ok.defic
 have h1c:=uv0 D t
 have hd:ubm Q wY+2950*z0.card+10050*(ugf D t).card≤14100*1476660+303512000:=by
  rw[z0c]
  change ubm Q wY≤level _ _ _ _ _ _ at wt
  clear * - wt debt h1c
  omega
 have ticket:SliceTicket u₀ u₁ q E P Az (4579999999900000000*q):=
  SliceTicket.lineOrder Q 7050 20000 (q*362279250) 21500000000 303512000
   (cap60 q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht sz van
   (fun z _=>uBkV (fun i=>lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
    disj hd k0 k1 k2)
 refine ⟨∅,1,fun _=>E,fun _=>4579999999900000000*q,fun _=>Finset.Subset.refl _,?_,fun _=>ticket,?_⟩
 ·intro z hz
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
 rw[Fin.sum_univ_one,Finset.card_empty]
 omega
end
end udI.Ledger
end
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end UnitLine60
