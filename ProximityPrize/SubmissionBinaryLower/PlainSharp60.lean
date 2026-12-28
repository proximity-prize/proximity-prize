import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
import ProximityPrize.SubmissionBinaryLower.FourthPoleTaper48
import ProximityPrize.SubmissionBinaryLower.DarbouxM4Lift51
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
import ProximityPrize.SubmissionBinaryLower.FourthRoofWr48
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ub7.ulB
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
section
def height (e extra k:ℕ):ℕ:=
 if k<=13537 then 5500*e else ((111685+extra-5*k)*e+4)/8
def index (E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows (e extra top:ℕ):=(Σk:Fin 22338,Fin (height e extra k)) × Fin (top+1)
private def ant (e extra k:ℤ):=(2*(111689+extra)-5*(k-1))*k*e
theorem wwU (e extra:ℕ):
  2*(∑k∈Finset.range 22338,height e extra k)<=(197321300+2200*extra)*e:=by
 have p: ∑k∈Finset.range 13538,height e extra k=13538*(5500*e):=by
  calc
   _ = ∑ _k∈Finset.range 13538,5500*e:=by
     refine Finset.sum_congr rfl fun k hk=>?_
     rw[Finset.mem_range] at hk
     simp[height,show k<=13537 by omega]
   _=_:=by simp
 have t:16*(∑k∈Finset.Ico 13538 22338,(height e extra k:ℤ)) <=
   ant e extra (22338:ℕ)-ant e extra (13538:ℕ):=by
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=>ant e extra k) (show 13538<=22338 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk=>?_
  rw[Finset.mem_Ico] at hk
  have d:8*(height e extra k)<=(111685+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right (by omega)]
   by_cases ze:e=0
   ·simp[ze]
   omega
  have fit:5*k<=111685+extra:=by omega
  zify [fit] at d
  unfold ant
  push_cast
  linarith only[d]
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 13538<=22338 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
theorem wt5 (e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((197321300+2200*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc]
 simp only[Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (wwU e extra)
theorem zcV (e extra E H k a:ℕ)
  (lo:1048575*k<= E)
  (nz:E< a+1048575*k)
  (even:(a+H*k)%2=0)
  (cap:a+1048575*k<= E+11000*e)
  (tilt:13537< k->4*(a+1048575*k)<=4*E+(111685+extra-5*k)*e):
  ∃ j:Fin (height e extra k),index E H k j=a:=by
 refine ⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
 ·unfold height
  split
  ·omega
  specialize tilt (by omega)
  omega
 ·unfold index
  simp only
  omega
end
section
open ul7
structure Corner (Q:K[X][X]) (w D k a:ℕ):Prop where
 nz:Q.coeff k≠0
 deg:(Q.coeff k).natDegree=a
 left: ∀j,j< k->Q.coeff j≠0->(Q.coeff j).natDegree+D*j< a+D*k
 right: ∀j,k< j->Q.coeff j≠0->(Q.coeff j).natDegree+w*j< a+w*k
omit [CharP K 2] in
theorem uAmx (P R:K[X]) (m n:ℕ) (pc:P.natDegree<= m) (rc:R.natDegree<= n):
  (P*R).coeff (m+n)=P.coeff m*R.coeff n:=by
 rw[coeff_mul,Finset.sum_eq_single_of_mem (m,n) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
 ·intro x hx ne
  rw[Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h:m< x.1
  ·rw[coeff_eq_zero_of_natDegree_lt (pc.trans_lt h),zero_mul]
  rw[coeff_eq_zero_of_natDegree_lt (rc.trans_lt (show n< x.2 by
   by_contra! h2
   exact ne (Prod.ext (by omega) (by omega)))),mul_zero]
omit [CharP K 2] in
theorem euler (R:K[X]) (j:ℕ):(X*R.derivative).coeff j=R.coeff j*j:=by
 cases j with
 | zero=>simp
 | succ j=>rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
omit [CharP K 2] in
theorem zI8 (R:K[X]):(X*R.derivative).natDegree<= R.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[euler,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
theorem parity (f h Q:K[X][X]) (w D H k a:ℕ)
  (corner:Corner Q w D k a)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H)
  (hc:∀j,h.coeff j≠0->(h.coeff j).natDegree+D*j<= H)
  (fc:∀j,f.coeff j≠0->(f.coeff j).natDegree+D*j+1<= H+D)
  (f0:(f.coeff 0).natDegree+1<= H+w)
  (f1:f.coeff 1=(h.coeff 0).derivative)
  (eq:flow f h Q=0):
  (a+H*k)%2=0:=by
 have x:(X*((h*dXBi Q).coeff k)).coeff (H+a)=
   (h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*a:=by
  rw[coeff_mul h (dXBi Q),Finset.mul_sum,finsetSum_coeff,
   Finset.sum_eq_single_of_mem (0,k) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))]
  ·simp only[coeff_dXBi]
   rw[mul_left_comm,uAmx _ _ _ _ hd.le ((zI8 _).trans corner.deg.le),
    euler,<-hd,<-corner.deg,coeff_natDegree,coeff_natDegree,mul_assoc]
  ·intro i hi ne
   rw[Finset.HasAntidiagonal.mem_antidiagonal] at hi
   rw[coeff_dXBi,mul_left_comm]
   by_cases p:h.coeff i.1=0
   ·simp[p]
   by_cases r:Q.coeff i.2=0
   ·simp[r]
   have jl:i.2< k:=by
    by_contra! h2
    exact ne (Prod.ext (by omega) (by omega))
   have c:=hc i.1 p
   have l:=corner.left i.2 jl r
   apply coeff_eq_zero_of_natDegree_lt
   refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_left (zI8 _) _) ?_)
   rw[<-hi,mul_add] at l
   omega
 have y:(X*((f*Q.derivative).coeff k)).coeff (H+a)=
   (h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*H*k:=by
  cases k with
  | zero=>
   simp only[mul_coeff_zero,coeff_derivative,Nat.cast_zero,zero_add,mul_one,mul_zero]
   by_cases r:Q.coeff 1=0
   ·simp[r]
   apply coeff_eq_zero_of_natDegree_lt
   have l:=corner.right 1 (by decide) r
   simp only[mul_zero,mul_one,add_zero] at l
   refine natDegree_mul_le.trans_lt ?_
   rw[natDegree_X]
   have b:=natDegree_mul_le (p:=f.coeff 0) (q:=Q.coeff 1)
   omega
  | succ k=>
   rw[coeff_mul f Q.derivative,Finset.mul_sum,finsetSum_coeff,
    Finset.sum_eq_single_of_mem (1,k) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm 1 k))]
   ·simp only[f1,coeff_derivative,<-Nat.cast_succ]
    rw[<-mul_assoc,<-mul_assoc,coeff_mul_natCast,
     uAmx _ _ _ _ ((zI8 _).trans hd.le) corner.deg.le,
     euler,<-hd,<-corner.deg,coeff_natDegree,coeff_natDegree]
    ring
   ·intro i hi ne
    rw[Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rw[coeff_derivative,<-Nat.cast_succ,<-mul_assoc,<-mul_assoc,coeff_mul_natCast]
    by_cases p:f.coeff i.1=0
    ·simp[p]
    by_cases r:Q.coeff (i.2+1)=0
    ·simp[r]
    suffices ((X*f.coeff i.1)*Q.coeff (i.2+1)).natDegree< H+a by
     rw[coeff_eq_zero_of_natDegree_lt this,zero_mul]
    refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _) ?_)
    rw[natDegree_X]
    by_cases z:i.1=0
    ·rw[z]
     have l:=corner.right (i.2+1) (by omega) r
     rw[show i.2=k+1 by omega,mul_add w _ 1,mul_one] at l
     rw[show i.2=k+1 by omega]
     omega
    have jl:i.2+1< k+1:=by
     by_contra! h2
     exact ne (Prod.ext (by omega) (by omega))
    have c:=fc i.1 p
    have l:=corner.left _ jl r
    rw[mul_add D i.2 1,mul_one,<-hi,mul_add] at l
    omega
 have fin:=congrArg (fun F:K[X][X]=>(X*F.coeff k).coeff (H+a)) eq
 simp only[flow,coeff_add,mul_add,x,y,coeff_zero,mul_zero] at fin
 have mul:(h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*((a+H*k:ℕ):K)=0:=by
  push_cast
  rw[mul_add,<-mul_assoc]
  exact fin
 exact Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff K 2 _).mp
  ((mul_eq_zero.mp mul).resolve_left (mul_ne_zero (leadingCoeff_ne_zero.mpr hn)
   (leadingCoeff_ne_zero.mpr corner.nz))))
end
section
omit [CharP K 2] in
theorem front (Q:K[X][X]) (D:ℕ) (_nz:Q≠0) (good:ℕ-> Prop)
  (some:∃j,Q.coeff j≠0/\good j):
  ∃ k,Q.coeff k≠0/\good k/\
   (∀ j,Q.coeff j≠0-> good j->(Q.coeff j).natDegree+D*j<=(Q.coeff k).natDegree+D*k)/\
   (∀ j,j< k->Q.coeff j≠0-> good j->(Q.coeff j).natDegree+D*j<(Q.coeff k).natDegree+D*k):=by
 let S:=Q.support.filter good
 let f (j:ℕ):=(Q.coeff j).natDegree+D*j
 have sn:S.Nonempty:=by
  obtain ⟨j,h,g⟩:=some
  exact ⟨j,Finset.mem_filter.mpr ⟨mem_support_iff.mpr h,g⟩⟩
 obtain ⟨j,hj,mj⟩:=Finset.exists_max_image S f sn
 have ex:∃l,l∈S/\f l=f j:=⟨j,hj,rfl⟩
 let k:=Nat.find ex
 have km:=Nat.find_spec ex
 change k∈S/\f k=f j at km
 obtain ⟨ks,kg⟩:=Finset.mem_filter.mp km.1
 refine ⟨k,mem_support_iff.mp ks,kg,?_,?_⟩
 ·intro l n g
  exact (mj l (Finset.mem_filter.mpr ⟨mem_support_iff.mpr n,g⟩)).trans km.2.ge
 ·intro l lt n g
  have e:l∈S:=Finset.mem_filter.mpr ⟨mem_support_iff.mpr n,g⟩
  exact lt_of_le_of_ne ((mj l e).trans km.2.ge) (fun eq=>Nat.find_min ex lt ⟨e,eq.trans km.2⟩)
def Cap (D B:ℕ) (Q:K[X][X]):Prop:=
 ∀ j,Q.coeff j≠0->(Q.coeff j).natDegree+D*j<= B
namespace Cap
omit [CharP K 2]
variable {D B E a:ℕ} {P Q:K[X][X]}
theorem weight (c:Cap D B Q):ubm Q D<= B:=by
 unfold ubm
 apply Finset.sup_le
 intro i hi
 exact c i (mem_support_iff.mp hi)
theorem zwS (h:ubm Q D<= B):Cap D B Q:=
 fun i hi=>(ukg Q D i hi).trans h
theorem zov (c:Cap D B Q) {i j:ℕ} (h:(Q.coeff i).coeff j≠0):j+D*i<= B:=by
 have nz:Q.coeff i≠0:=by intro he;simp[he] at h
 exact (Nat.add_le_add_right (le_natDegree_of_ne_zero h) _).trans (c i nz)
theorem xI7 (c:∀i j,(Q.coeff i).coeff j≠0-> j+D*i<= B):Cap D B Q:=by
 intro i hi
 exact c i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
theorem mono (c:Cap D B Q) (h:B<= E):Cap D E Q:=fun i hi=>(c i hi).trans h
theorem zero:Cap D B (0:K[X][X]):=by simp[Cap]
theorem const (p:K[X]) (h:p.natDegree<= B):Cap D B (C p):=by
 intro i hi
 by_cases z:i=0
 ·simpa only [z,coeff_C_zero,mul_zero,add_zero] using h
 ·exact (hi (by simp[coeff_C,z])).elim
theorem one:Cap D 0 (1:K[X][X]):=by
 simpa only [C_1] using (const (D:=D) (1:K[X]) (show (1:K[X]).natDegree<=0 by simp))
theorem mul (p:Cap D B P) (q:Cap D E Q):Cap D (B+E) (P*Q):=by
 by_cases h:P=0
 ·rw[h,zero_mul];exact zero
 by_cases g:Q=0
 ·rw[g,mul_zero];exact zero
 exact zwS ((uAnX _ _ _ h g).trans (Nat.add_le_add p.weight q.weight))
theorem pow (p:Cap D B P) (m:ℕ):Cap D (m*B) (P^m):=by
 induction m with
 | zero=>rw[pow_zero,zero_mul];exact one
 | succ m ih=>rw[pow_succ,Nat.succ_mul];exact ih.mul p
theorem add (p:Cap D B P) (q:Cap D B Q):Cap D B (P+Q):=by
 apply xI7
 intro i j h
 by_contra! hi
 have z:(P.coeff i).coeff j=0:=by by_contra hz;exact (not_le_of_gt hi) (p.zov hz)
 have w:(Q.coeff i).coeff j=0:=by by_contra hz;exact (not_le_of_gt hi) (q.zov hz)
 simp[z,w] at h
end Cap
omit [CharP K 2] in
theorem zAQ (Q:K[X][X]) (w e E:ℕ) (ep:0< e) (bad:¬Cap w E Q):
  ∃ k a,Corner Q w (w+e) k a/\E< a+w*k/\
   (∀ j,Q.coeff j≠0->E<(Q.coeff j).natDegree+w*j->
    (Q.coeff j).natDegree+(w+e)*j<= a+(w+e)*k):=by
 have nz:Q≠0:=by intro z;rw[z] at bad;exact bad Cap.zero
 unfold Cap at bad
 push Not at bad
 obtain ⟨k,kn,kg,m,l⟩:=front Q (w+e) nz (fun j=>E<(Q.coeff j).natDegree+w*j) bad
 refine ⟨k,_,⟨kn,rfl,?_,?_⟩,kg,m⟩
 ·intro j h q
  by_cases hj:E<(Q.coeff j).natDegree+w*j
  ·exact l j h q hj
  have el:=Nat.mul_le_mul_left e h.le
  rw[add_mul,add_mul]
  omega
 ·intro j h q
  by_cases hj:E<(Q.coeff j).natDegree+w*j
  ·have el:=Nat.mul_lt_mul_of_pos_left h ep
   have max:=m j q hj
   rw[add_mul,add_mul] at max
   omega
  omega
end
section
omit [CharP K 2]
theorem uCDp (h P:K[X][X]) (H D j:ℕ)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap D H h)
  (pn:P.coeff j≠0) (l:∀i,i< j->P.coeff i≠0->
    (P.coeff i).natDegree+D*i<(P.coeff j).natDegree+D*j):
  ((h*P).coeff j).coeff (H+(P.coeff j).natDegree)≠0:=by
 rw[coeff_mul h P,finsetSum_coeff,Finset.sum_eq_single_of_mem (0,j) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))]
 ·rw[uAmx _ _ _ _ hd.le le_rfl,<-hd,coeff_natDegree,coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (leadingCoeff_ne_zero.mpr pn)
 ·intro i hi ne
  rw[Finset.HasAntidiagonal.mem_antidiagonal] at hi
  by_cases p:h.coeff i.1=0
  ·simp[p]
  by_cases r:P.coeff i.2=0
  ·simp[r]
  have jl:i.2< j:=by
   by_contra! h2
   exact ne (Prod.ext (by omega) (by omega))
  have c:=hc i.1 p
  have q:=l i.2 jl r
  rw[show D*j=D*i.1+D*i.2 by rw[<-mul_add,hi]] at q
  exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
theorem uAu5 (h P Q R:K[X][X]) (u:K[X]) (w D H B k a:ℕ)
  (corner:Corner Q w D k a)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap D H h)
  (un:u≠0) (eq:C u*Q=h*P+R)
  (rc:Cap D B R) (rb:B< u.natDegree+a+D*k):k<= P.natDegree:=by
 have n:((C u*Q).coeff k).coeff (u.natDegree+a)≠0:=by
  rw[coeff_C_mul,<-corner.deg,coeff_mul_degree_add_degree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr un) (leadingCoeff_ne_zero.mpr corner.nz)
 have dn:((h*P).coeff k).coeff (u.natDegree+a)≠0:=by
  have r:(R.coeff k).coeff (u.natDegree+a)=0:=by by_contra! nz;exact (not_le_of_gt rb) (rc.zov nz)
  rw[eq,coeff_add,coeff_add,r,add_zero] at n
  exact n
 have p:P≠0:=by intro z;simp[z] at dn
 have some: ∃i,P.coeff i≠0/\True:=⟨P.natDegree,by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr p,trivial⟩
 obtain ⟨j,pj,_,m,l⟩:=front P D p (fun _=>True) some
 have c:Cap D ((P.coeff j).natDegree+D*j) P:=fun i h=>m i h trivial
 have b:=(hc.mul c).zov dn
 have rn:(R.coeff j).coeff (H+(P.coeff j).natDegree)=0:=by
  by_contra! nz
  have v:=rc.zov nz
  omega
 have t:=uCDp h P H D j hn hd hc pj (fun i r n=>l i r n trivial)
 have z:((C u*Q).coeff j).coeff (H+(P.coeff j).natDegree)≠0:=by
  rw[eq,coeff_add,coeff_add,rn,add_zero]
  exact t
 rw[coeff_C_mul] at z
 have q:Q.coeff j≠0:=by intro r;simp[r] at z
 have e:=(le_natDegree_of_ne_zero z).trans natDegree_mul_le
 by_contra! lo
 have r:=corner.left j ((le_natDegree_of_ne_zero pj).trans_lt lo) q
 omega
def wl5 (h Q:K[X][X]) (D E e extra:ℕ):Prop:=
 ∀ L:ℕ,L<2200-> ∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0/\
  C u*Q=h^(2200-L)*P+R/\P.natDegree<=13537+extra+4*L/\
  Cap D B R/\B+(L+1)*e<= u.natDegree+E+24537*e
theorem wwx (h Q:K[X][X]) (w e H E k a extra:ℕ)
  (ep:0< e) (corner:Corner Q w (w+e) k a)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (hc:Cap (w+e) H h)
  (tc:wl5 h Q (w+e) E e extra)
  (kb:k<=22337) (cap:a+(w+e)*k<= E+24537*e):
  4*(a+w*k)<=4*E+(111685+extra-5*k)*e:=by
 let σ:=E+24537*e-(a+(w+e)*k)
 have high:k*e<=22337*e:=Nat.mul_le_mul_right _ kb
 have eq:σ+(a+w*k)+k*e=E+24537*e:=by
  dsimp only[σ]
  rw[add_mul,mul_comm e k] at cap ⊢
  omega
 have sum:k*e<=(13537+extra)*e+4*σ:=by
  by_cases big:2200*e<=σ
  ·rw[add_mul]
   omega
  let L:=σ/e
  have ll:L<2200:=(Nat.div_lt_iff_lt_mul ep).mpr (by omega)
  have em:L*e<=σ:=Nat.div_mul_le_self _ _
  have el:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul ep).mp (Nat.lt_succ_self _)
  obtain ⟨u,P,R,B,un,ea,pc,rc,rb⟩:=tc L ll
  have pw:(h^(2200-L)).coeff 0=(h.coeff 0)^(2200-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have hn':(h^(2200-L)).coeff 0≠0:=by
   rw[pw]
   exact pow_ne_zero _ hn
  have hd':((h^(2200-L)).coeff 0).natDegree=(2200-L)*H:=by
   rw[pw,natDegree_pow,hd]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k]
   omega
  have kk:=uAu5 _ _ Q _ u _ _ _ B _ _ corner hn' hd' (hc.pow _) un ea rc b
  have z:=Nat.mul_le_mul_right e (kk.trans pc)
  rw[add_mul,mul_assoc] at z
  omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 111685,add_mul 13537] at *
 omega
end
section
structure Shift (f h:K[X][X]) (D H e β:ℕ) where
 u:K[X]
 A:K[X][X]
 δ:K[X][X]
 un:u≠0
 eq:C u*f=δ+A*h
 ac:Cap D (u.natDegree+(D-1)) A
 dc:Cap D (u.natDegree+H+(D-1-e)) δ
 ad:A.natDegree<=1+β
 dd:δ.natDegree<=5+β
private def Part (h:K[X][X]) (D s J B β L:ℕ) (Q:K[X][X]):Prop:=
 ∃P R:K[X][X],Q=h^(s-L)*P+R/\P.natDegree<= J+β*s+4*L/\Cap D B R
section
omit [CharP K 2]
private theorem wq7 {h:K[X][X]} {D s J B β L:ℕ}:Part h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private theorem znc {h:K[X][X]} {D s J B β L:ℕ}
  {I:Type} {S:Finset I} {f:I-> K[X][X]}
  (p:∀i∈S,Part h D s J B β L (f i)):Part h D s J B β L (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact wq7
 | @insert i S hn ih=>
  obtain ⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _)
  obtain ⟨P',R',eq',pd',rc'⟩:=ih (fun l hl=>p l (Finset.mem_insert_of_mem hl))
  refine ⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩
  rw[Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]
private theorem castcap (D m:ℕ):Cap D 0 (m:K[X][X]):=by
 rw[<- C_eq_natCast]
 apply Cap.const
 rw[<- C_eq_natCast,natDegree_C]
private theorem castdeg (m:ℕ):(m:K[X][X]).natDegree=0:=by
 rw[<- C_eq_natCast,natDegree_C]
private theorem lowDegree {g δ A h:K[X][X]} {u:K[X]} {s j l L J β n:ℕ}
  (gs:g.natDegree+j<= J) (dd:δ.natDegree<=5+β) (ad:A.natDegree<=1+β)
  (hd:h.natDegree<=4) (js:j<= s) (lj:l<= j) (ll:l<= L):
  (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree<= J+β*s+4*L:=by
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 have c:(C u^(s-j)).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree<=
   g.natDegree+l*(5+β)+(j-l)*(1+β):=by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ ad))
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ dd))
  exact natDegree_mul_le.trans (by rw[c,zero_add])
 rw[castdeg,add_zero]
 refine (Nat.add_le_add b (natDegree_pow_le_of_le _ hd)).trans ?_
 have βb:=Nat.mul_le_mul_right β js
 zify [lj,ll] at gs βb ⊢
 linarith only[gs,βb]
private theorem zyF {W D B H U e s j l L:ℕ}
  (de:e<= D-1) (js:j<= s) (lj:l<= j) (ll:L< l) (gb:B+j*(D-1)<= W):
  (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H <=
   W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le
 have b:=Nat.mul_le_mul_right e ll
 zify [js,lj,de] at b gb ⊢
 linarith only[b,gb]
private theorem zvA {f h g:K[X][X]} {W D H e s j J β L:ℕ}
  (t:Shift f h D H e β)
  (hc:Cap D H h) (hd:h.natDegree<=4) (de:e<= D-1) (js:j<= s) (ls:L<= s)
  (gs:g.natDegree+j<= J) (gb:∀i,g.coeff i≠0->(g.coeff i).natDegree+D*i+j*(D-1)<= W):
  Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have form:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,<-t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[<-pow_add,Nat.sub_add_cancel js]]
  ring
 rw[form,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply znc
 intro l hl
 have lj:l<= j:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
 by_cases ll:l<= L
 ·refine ⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
    lowDegree gs t.dd t.ad hd js lj ll,Cap.zero⟩
  have cp:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[<-pow_add,<-pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[cp];ring
 ·by_cases gz:g=0
  ·simp only[gz,mul_zero,zero_mul];exact wq7
  have ww:j*(D-1)<= W:=by
   have c:=gb g.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr gz)
   omega
  have gc:Cap D (W-j*(D-1)) g:=fun i hi=>Nat.le_sub_of_add_le (gb i hi)
  refine ⟨0,_,by rw[mul_zero,zero_add],by simp,?_⟩
  have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul gc).mul
   (((t.dc.pow l).mul ((t.ac.mul hc).pow (j-l))).mul (castcap D (j.choose l)))).mul (hc.pow (s-j))
  exact z.mono (zyF de js lj (by omega) (by omega))
end
theorem truncate (F G:K[X][X][X]) (W H e β:ℕ)
  (t:Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
  (hc:Cap (1048575+e) H (F.coeff 1)) (hd:(F.coeff 1).natDegree<=4)
  (gw:wdeg (1048575+e) G<= W+24537*e)
  (gt:totalDegree G<=13537):
  wl5 (F.coeff 1) (F.resultant G 1 2200) (1048575+e) (W+2200*H) e (β*2200):=by
 intro L l
 let B:=W+24537*e+2200*H+2200*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 2200 13537 B β L
   (C (t.u^2200)*(F.resultant G 1 2200)):=by
  rw[unr,Finset.mul_sum]
  apply znc
  intro j hj
  by_cases nz:G.coeff j=0
  ·simp only[nz,zero_mul,mul_zero];exact wq7
  refine zvA t hc hd (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l.le
   (u5n (upw.mp gt) j nz) ?_
  intro i hi
  rw[mul_comm (1048575+e) i]
  exact (ug4 _ _ _).mp gw j i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
 obtain ⟨P,R,eq,pd,rc⟩:=p
 refine ⟨t.u^2200,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩
 have b:(L+1)*e<=2200*e:=Nat.mul_le_mul_right _ l
 rw[natDegree_pow]
 unfold B
 omega
end
section
open ul7
section
structure Roof (F:K[X][X][X]) (H e β:ℕ):Prop where
 slope:F.natDegree<=1
 hn:(F.coeff 1).coeff 0≠0
 hd:((F.coeff 1).coeff 0).natDegree=H
 hc:Cap (1048575+e) H (F.coeff 1)
 hy:(F.coeff 1).natDegree<=4
 fc: ∀j,(F.coeff 0).coeff j≠0->
  ((F.coeff 0).coeff j).natDegree+(1048575+e)*j+1<= H+(1048575+e)
 f0:((F.coeff 0).coeff 0).natDegree+1<= H+1048575
 f1:(F.coeff 0).coeff 1=((F.coeff 1).coeff 0).derivative
 shift:Nonempty (Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
omit [CharP K 2] in
theorem Roof.fw {F:K[X][X][X]} {H e β:ℕ} (p:Roof F H e β):
  wdeg (1048575+e) F<= H+(1048575+e-1):=by
 apply (ug4 _ _ _).mpr
 intro l j a n
 have nz:(F.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:F.coeff l≠0:=by intro z;simp[z] at nz
 have h:=(le_natDegree_of_ne_zero k).trans p.slope
 have t:=le_natDegree_of_ne_zero n
 rw[mul_comm j]
 interval_cases l
 ·have c:=p.fc j nz
  omega
 ·have c:=p.hc j nz
  omega
omit [CharP K 2] in
theorem raising (G:K[X][X][X]) (W e:ℕ)
  (gw:wdeg 1048575 G<= W+11000*e) (gt:totalDegree G<=13537):
  wdeg (1048575+e) G<= W+24537*e:=by
 apply (ug4 _ _ _).mpr
 intro l j a n
 have nz:(G.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:G.coeff l≠0:=by intro z;simp[z] at nz
 have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero nz) _).trans
  (u5n (upw.mp gt) l k)
 have w:=(ug4 _ _ _).mp gw l j a n
 have high:=Nat.mul_le_mul_right e d
 rw[add_mul] at high
 rw[show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
 have base:a+j*1048575+l*1048574<= W+11000*e:=w
 clear*-base high
 rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add base high
 rw[add_assoc W,<-add_mul 11000] at h
 convert h using 1
 ac_rfl
private theorem FuQ (F:K[X][X][X]) (R:K[X][X]) (W H e β:ℕ)
  (lo:1048575*22337<= W+2200*H) (ep:0< e)
  (p:Roof F H e β)
  (old:Cap 1048575 (W+2200*H+11000*e) R)
  (qd:R.natDegree<=22337)
  (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 22338,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0)
  (fresh:Cap (1048575+e) (W+2200*H+24537*e) R)
  (tc:wl5 (F.coeff 1) R (1048575+e) (W+2200*H) e (β*2200)):
  Cap 1048575 (W+2200*H) R:=by
 by_contra bad
 obtain ⟨k,a,c,n,_⟩:=zAQ R _ _ _ ep bad
 have kb:=(le_natDegree_of_ne_zero c.nz).trans qd
 have cap:=old k c.nz
 have alt:=fresh k c.nz
 rw[c.deg] at cap alt
 have even:=parity _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 flow0
 have top:=wwx _ R _ _ _ _ _ _ _ ep c p.hn p.hd p.hc tc kb alt
 obtain ⟨j,eq⟩:=zcV e (β*2200) (W+2200*H) H k a (by omega) n even cap (fun _=>top)
 have zz:(R.coeff k).coeff (index (W+2200*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at zz
 exact leadingCoeff_ne_zero.mpr c.nz zz
theorem wwS (F G:K[X][X][X]) (W H e β:ℕ)
  (lo:1048575*22337<= W+2200*H) (ep:0< e)
  (p:Roof F H e β) (R:K[X][X]) (eq:R=F.resultant G 1 2200)
  (gw:wdeg 1048575 G<= W+11000*e) (gt:totalDegree G<=13537)
  (old:Cap 1048575 (W+2200*H+11000*e) R)
  (qd:R.natDegree<=22337)
  (flow0:flow (F.coeff 0) (F.coeff 1) R=0)
  (z:∀k:Fin 22338,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0):
  Cap 1048575 (W+2200*H) R:=by
 have w:=raising G W e gw gt
 have fresh:Cap (1048575+e) (W+2200*H+24537*e) R:=by
  apply Cap.zwS
  have d:=uu4 F G (1048575+e) _ _ 1 2200 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d
  rw[eq]
  omega
 obtain ⟨t⟩:=p.shift
 refine FuQ F R W H e β lo ep p old qd flow0 z fresh ?_
 rw[eq]
 exact truncate F G W H e β t p.hc p.hy w gt
end
section
def many (F:ContactPoly (Polynomial K)) (H e β top:ℕ):Prop:=
 e=0\/∃S:Finset K,top< S.card/\∀z∈S,Roof (ubu F z) H e β
def check (E H e β top:ℕ):Tri K→ₗ[K] (Rows e (β*2200) top-> K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
theorem row_zero (Q:Tri K) (E H e β top:ℕ)
  (test:check E H e β top Q=0)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)
  (z:K) (k:Fin 22338) (j:Fin (height e (β*2200) k)):
  ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro l
  rw[coeff_zero]
  by_cases h:l<= top
  ·exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
 rw[wjN,coeff_map,t,map_zero]
theorem zBz (Q:Tri K) (S:Finset K) (w E top:ℕ)
  (size:top< S.card) (zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)
  (c:∀z∈S,Cap w E (specialize Q z)):
  ubm Q w<= E:=by
 unfold ubm
 apply Finset.sup_le
 intro k hk
 let j:=(Q.coeff k).natDegree
 by_contra! h
 have n:(Q.coeff k).coeff j≠0:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp hk)
 apply n
 apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Subtype.val_injective:Function.Injective (fun z:S=>(z:K)))
 ·intro z
  by_contra! nz
  have e:((specialize Q z).coeff k).coeff j≠0:=by rw[wjN,coeff_map,coe_evalRingHom];exact nz
  exact (not_le_of_gt h) ((c z z.property).zov e)
 ·rw[Fintype.card_coe]
  exact (zz _ _).trans_lt size
theorem zw5 (Q:Tri K) (z:K) (w E:ℕ)
  (cap:ubm Q w<= E):Cap w E (specialize Q z):=by
 intro k h
 rw[wjN] at h ⊢
 have n:Q.coeff k≠0:=by intro he;rw[he,Polynomial.map_zero] at h;exact h rfl
 exact (Nat.add_le_add_right natDegree_map_le _).trans ((ukg Q w k n).trans cap)
omit [CharP K 2] in
theorem zBC (G:ContactPoly (Polynomial K)) (z:K) (J:ℕ)
  (c:totalDegree G<= J):totalDegree (ubu G z)<= J:=by
 apply upw.mpr
 intro k j h
 simp[ubu,coeff_map,(upw.mp c) k j h]
end
theorem ztU (F G:ContactPoly (Polynomial K)) (W H e β top:ℕ)
  (lo:1048575*22337<= W+2200*H) (m:many F H e β top)
  (lf:F.natDegree<=1) (df:contactDeriv F=0)
  (gs:G.natDegree<=2200) (dg:contactDeriv G=0)
  (gw:wdeg 1048575 G<= W+11000*e) (gt:totalDegree G<=13537)
  (Q:Tri K) (eq:Q=F.resultant G 1 2200)
  (qd:Q.natDegree<=22337)
  (zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)
  (old:ubm Q 1048575<= W+2200*H+11000*e)
  (test:check (W+2200*H) H e β top Q=0):
  ubm Q 1048575<= W+2200*H:=by
 by_cases zero:e=0
 ·simpa only [zero,mul_zero,add_zero] using old
 obtain ⟨S,sz,g⟩:=m.resolve_left zero
 refine zBz Q S _ _ _ sz zz ?_
 intro z hz
 have t:=row_zero Q _ _ _ _ _ test zz z
 have c:=zw5 Q z _ _ old
 have b:(specialize Q z).natDegree<=22337:=natDegree_map_le.trans qd
 have f:=zn1 F G 2200 lf gs df dg (by decide) z
 rw[<-eq] at f
 exact wwS (ubu F z) (ubu G z) W H e β lo (by omega) (g z hz)
  (specialize Q z) (by rw[eq,wmJ])
  (urK.uzR _ _ _ gw z) (zBC G z _ gt) c b f t
end
section
def Ready (F:ContactPoly (Polynomial K)) (S:Finset K) (H e β:ℕ):Prop:=
 ∀z∈S,0< e->Roof (ubu F z) H e β
omit [CharP K 2] in
theorem Ready.many {F:ContactPoly (Polynomial K)} {S:Finset K} {H e β top:ℕ}
  (r:Ready F S H e β) (sz:top< S.card):many F H e β top:=by
 by_cases z:e=0
 ·exact .inl z
 exact .inr ⟨S,sz,fun i hi=>r i hi (by omega)⟩
omit [CharP K 2] in
theorem qa4 (Q:K[X][X]) (P:K[X]) (w E:ℕ)
  (pc:P.natDegree<= w) (c:Cap w E Q):(Q.eval P).natDegree<= E:=by
 apply ucD.u7G _ _ _ _ pc
 intro i hi
 rw[mul_comm i];exact c i hi
omit [CharP K 2] in
theorem qgR (h:K[X][X]) (P:K[X]) (w H e:ℕ) (pc:P.natDegree<= w) (ep:0< e)
  (hn:h.coeff 0≠0) (hd:(h.coeff 0).natDegree=H) (c:Cap (w+e) H h):
  h.eval P≠0/\(h.eval P).natDegree=H:=by
 have peak:(h.eval P).coeff H≠0:=by
  have ev:h.eval P=∑ j∈Finset.range (h.natDegree+1),h.coeff j*P^j:=by
   unfold Polynomial.eval
   simpa only [RingHom.id_apply] using h.eval₂_eq_sum_range' (RingHom.id K[X]) (Nat.lt_succ_self h.natDegree) P
  rw[ev,finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  ·rw[pow_zero,mul_one,<-hd,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn
  ·intro j _ jn
   by_cases z:h.coeff j=0
   ·simp[z]
   have b:=c j z
   have g:0< e*j:=Nat.mul_pos ep (by omega)
   rw[add_mul,mul_comm w j] at b
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    ((Nat.add_le_add_left (natDegree_pow_le_of_le j pc) _).trans_lt (by omega)))
 exact ⟨fun z=>peak (by rw[z,coeff_zero]),le_antisymm
  (qa4 h P _ _ (pc.trans (Nat.le_add_right w e)) c) (le_natDegree_of_ne_zero peak)⟩
theorem qBJ (F G:ContactPoly (Polynomial K)) (S:Finset K) (W H e β:ℕ)
  (r:Ready F S H e β)
  (gs:G.natDegree<=2200) (gw:wdeg 1048575 G<= W+11000*e)
  (wc:ubm (F.resultant G 1 2200) 1048575<= W+2200*H)
  (z:K) (hz:z∈S) (P:K[X]) (pd:P.natDegree<=1048575)
  (onF:evalContact (ubu F z) P=0):
  (evalContact (ubu G z) P).natDegree<= W:=by
 by_cases zero:e=0
 ·rw[zero,mul_zero,add_zero] at gw
  exact uy6 _ _ (by decide) _ _ pd
   (urK.uzR _ _ _ gw z)
 have ep:0< e:=by omega
 have p:=r z hz ep
 have c:=zw5 _ z _ _ wc
 rw[wmJ] at c
 have d:=qa4 _ _ _ _ pd c
 obtain ⟨hn,hd⟩:=qgR _ _ _ _ _ pd ep p.hn p.hd p.hc
 by_cases n:evalContact (ubu G z) P=0
 ·rw[n,natDegree_zero];exact Nat.zero_le _
 rw[uzM (ubu F z) (ubu G z) P 2200 p.slope (natDegree_map_le.trans gs) onF,
  natDegree_mul (pow_ne_zero _ hn) n,natDegree_pow,hd] at d
 omega
end
end
end
end ProximityPrize.SubmissionBinaryLower.ub7.ulB
end
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB
open Polynomial ubi ubw ucq
section
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι-> K[X]} {k:ι->ℕ} {U:Finset ι}
  {S:Finset K} {P:K-> K[X]} {t:K[X]} {H:ℕ}
open uf8
namespace wfu
variable (p:wfu F x y k U S P t H)
set_option maxHeartbeats 2000000 in
theorem uBOt [Fintype K] {E:Type} (w W WF s q T J d b e β:ℕ) (bonus:K->ℕ) (h:ℕ)
  (R:Finset ι) (mov:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (hw:1< w) (lf:F.natDegree<=1) (df:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (hy:∀i,(y i).natDegree<= q) (hf:mixed q F<= H)
  (room:T+s*H+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<= H) (sj:s<= J) (even:s%2=0)
  (ww:w=1048575) (ss:s=2200) (jj:J=13537)
  (lo:w*(J+4*s)<= W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β):
  ∃A:Global K w (W+11000*e) s q T→ₗ[K] (Rows e (β*2200) (T+s*H)⊕E⊕p.Charge s J (T+s*H) d b-> K),
   ∀u:Global K w (W+11000*e) s q T,totalDegree (source q T u)<= J->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<= J+4*s->
   (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h)->
   A u=0->wpF F (source q T u) x y k U S P t s d b/\Moved x S P t bonus F (source q T u)/\
    ubm (F.resultant (source q T u) 1 s) w<= W+s*(WF-(w-1)):=by
 obtain ⟨av,lv⟩:=mov
 obtain ⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q lf df hy hf room tr size qh sj even
 let c:Tri K→ₗ[K] (Rows e (β*2200) (T+s*H)-> K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine ⟨(stack c (stack av at₁)).comp (raw F w (W+11000*e) s q T),?_⟩
 intro u td qn qd ord tests
 let G:=source q T u
 let Q:=F.resultant G 1 s
 obtain ⟨tc,tx⟩:=wrI c (stack av at₁) Q tests
 obtain ⟨tv,tt⟩:=wrI av at₁ Q tx
 obtain ⟨dg,gs,gw,gz⟩:=unI (show 0< w by omega) u
 have wt:=ubo.uv9 F G q H T s hf gz
 have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=wt j i l hn
  simp only[zero_mul,zero_add,one_mul] at hh
  omega
 have h:ubm Q w<= W+s*(WF-(w-1)):=by
  have old:ubm Q w<= W+s*(WF-(w-1))+11000*e:=by
   rw[add_right_comm]
   simpa only [one_mul] using uu4 F G w WF (W+11000*e) 1 s fweight gw (by simpa using hwf)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J
  exact ztU F G W (WF-(1048575-1)) e β (T+2200*H) lo m lf df gs dg gw td Q rfl qd zz old tc
 refine ⟨lt G gs dg td Q rfl qn qd zz wt tt,lv G gs dg Q rfl qd zz ?_ ord tv,h⟩
 intro j
 by_cases hj:Q.coeff j=0
 ·simp[hj]
 exact Nat.le_sub_of_add_le ((ukg Q w j hj).trans h)
end wfu
end
end
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" =>Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
theorem uAru {w W WF s q T H J d d1 e β:ℕ} {bonus:K->ℕ}
  (hw:1< w) (hs:1<= s)
  (x:I↪K) (y:I-> K[X]) (reg:R-> I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (mark: ∀ i,b i≠0->
   ∃ r:R,reg r=i/\br r=b i)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (_fweight:wdeg w F<= WF) (_hwf:w-1<= WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (u:Global K w (W+11000*e) s q T) (v:Aux K m k s 1 q T H)
  (proper:resultant F (source q T u) 1 s≠0)
  (qcap:(resultant F (source q T u) 1 s).natDegree<= J+4*s)
  (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
  (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<= J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
  (U:Finset I) (S:Finset K) (P₀:K-> K[X]) (t:K[X])
  (p:wfu F x y k U S P₀ t H)
  (ww:w=1048575) (ss:s=2200) (r:Ready F S (WF-(w-1)) e β)
  (law:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s))->
    wpF F (source q T u) x y k U S P₀ t s d d1/\Moved x S P₀ t bonus F (source q T u)/\
    ubm (F.resultant (source q T u) 1 s) w<= W+s*(WF-(w-1))):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s/\
   excluded.card<= Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H)/\
   ubm Q' w+2*depth*regularSites.card<= W+s*(WF-(w-1))/\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
   ∀ z∉excluded,z∈S-> ∀ (fits:Finset I),(P₀ z).natDegree<= w->evalContact (ubu F z) (P₀ z)=0->
    (∀ i,i∈fits↔(P₀ z).eval (x i)=(y i).eval z)->
    (∀i,k i=0->i∈fits->(uht.fibre F (x i) (y i) 1).eval z≠0)->
    W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z->
    BCHKSSubstitutionVanish.triEval Q' z (P₀ z)=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 obtain ⟨fp,mv,wc⟩:=law ordR
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I) (hi:i∈regularSites):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have locAll (r:R):C ((X:(Polynomial K)[X])-C (C (x (reg r))))^(2*br r)∣Q:=by
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 have regForm (r:R):ordinateHom (x (reg r)) (y (reg r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (reg r))):=by
  have h:=ord (reg r)
  rw[kreg r] at h
  simpa only [und.top F _ _ quartic.le] using
   u9P.form hw0 (x (reg r)) (y (reg r)) fc F heq h slope inv quartic.le
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=>x (reg r)) Finset.univ
  (fun r _=>u1O.uAVn F _ _ (regF r) (regForm r))
 have zcap (j a:ℕ):((Q.coeff j).coeff a).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne
  simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h
  omega
 have loss:excluded.card<= Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree<= J+4*s:=by
  change Q.natDegree<= J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card<= W+s*(WF-(w-1)):=by
  have h:ubm Q w<= W+s*(WF-(w-1)):=wc
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i fhn
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i):=by
   apply (ordGE_iff proper _ _ _).mp
   exact p.line s d d1 G fp i (m i) fhn (ordR i)
  omega
 ·intro z hz zS fits pd onF agree unitfit load
  let P:=P₀ z
  let n (i:I):=if i∈fits then 2*m i else 2*b i
  have div (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
   by_cases h:i∈fits
   ·rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.fitted (x i) (y i) z P fc (decode (width q T) u)
     (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (primary i) (heq ▸ onF) ((agree i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   ·simp[b0]
   obtain ⟨r,hr,dR⟩:=mark i b0
   have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=>h ((agree i).mpr eq)
   have dep:br r=b (reg r):=dR.trans (congrArg b hr).symm
   rw[<-hr,<-dep]
   exact und.uAWl F G (x (reg r)) (y (reg r)) z P s (br r)
    slope.le Gs onF (regForm r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (locAll r)
  have dG:(evalContact (ubu G z) P).natDegree<= W:=by
   subst w s
   exact qBJ F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF
  have miss (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   obtain ⟨r,hr,_⟩:=mark i hb
   have h:=kreg r
   rw[hr,hk] at h
   contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS onF fits m b agree unitfit miss div dG load
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s slope.le Gs (by omega) z P onF vanish
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
end ProximityPrize.SubmissionBinaryLower.ub7
end
end
section
section UnitRowShape68
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace ufN
section
def height (d k:ℕ):ℕ:=
 if k<2400 then
  (21666740000+460114800*d-1048575*k-2065700*(13028-k))/2+1
 else if k<9028 then
  (21641740000+460114800*d-1048575*k-2065700*(13028-k))/2+1
 else
  (21740000000+460114800*d-1048575*k-2094152*(13028-k))/2+1
def charge (d k:ℕ):ℤ:=(5250-free 2200 1050 k:ℕ)*(height d k:ℤ)
def ant (a b c e:ℤ) (k:ℕ):ℤ:=
 let n:ℤ:=k
 a*c*(n-1)*n*(2*n-1)+3*(a*e+b*c)*n*(n-1)+6*b*e*n
theorem delta (a b c e:ℤ) (k:ℕ):
  ant a b c e (k+1)-ant a b c e k=6*(a*k+b)*(c*k+e):=by
 dsimp only[ant]
 push_cast
 ring
theorem chunk (d i j:ℕ) (a b c e:ℤ) (ij:i<= j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5250-free 2200 1050 k:ℕ)<= a*k+b/\2*(height d k:ℤ)<= c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<= ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold charge
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem total (d:ℕ) (lo:36<= d):
  ∑ k∈Finset.range 19590,charge d k<=0x22f829bd95bd04e+0x374ef9198179a8*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4600,charge d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:5250-free 2200 1050 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let g0:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have t1:=chunk d 4600 8800 5 (-23000) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=chunk d 8800 9028 0 21000 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=chunk d 9028 13028 0 21000 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=chunk d 13028 19590 0 21000 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 4600<=8800 by decide),z]
 unfold ant at t1 t2 t3 t4
 dsimp[e,f,g] at t1 t2 t3 t4
 linarith only[t1,t2,t3,t4]
end
section
abbrev Rows (q d:ℕ):=rows 2200 1050 19589 q (height d)
theorem price (q d:ℕ) (lo:36<= d):
  (2:ℤ)*Fintype.card (Rows q d)<= q*(0x45f0537b2b7a09c+0x6e9df23302f350*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(5250-free 2200 1050 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
def uji (d k:ℕ):ℤ:=(8210-free 2200 1642 k:ℕ)*(height d k:ℤ)
theorem uoq (d i j:ℕ) (a b c e:ℤ) (ij:i<= j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(8210-free 2200 1642 k:ℕ)<= a*k+b/\2*(height d k:ℤ)<= c*k+e):
  48*(∑k∈Finset.Ico i j,uji d k)<= ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) ij,Finset.mul_sum]
 refine Finset.sum_le_sum fun k hk=>?_
 rw[delta]
 unfold uji
 obtain ⟨l,r⟩:=bound k hk
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
theorem u88 (d:ℕ) (lo:36<= d):
  ∑ k∈Finset.range 19590,uji d k<=0x36b7b2166338480+0x5e6fd8375b92e8*(d:ℤ):=by
 have z: ∑ k∈Finset.range 2232,uji d k=0:=by
  refine Finset.sum_eq_zero fun k hk=>?_
  rw[Finset.mem_range] at hk
  have e:8210-free 2200 1642 k=0:=by unfold free;omega
  simp[uji,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let g0:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have t0:=uoq d 2232 2400 5 (-11160) 1017125 g0 (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g0];split_ifs<;>omega)
 have t1:=uoq d 2400 8800 5 (-11160) 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t2:=uoq d 8800 9028 0 32840 1017125 g (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,g];split_ifs<;>omega)
 have t4:=uoq d 9028 13028 0 32840 1045577 f (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e,f];split_ifs<;>omega)
 have t3:=uoq d 13028 19590 0 32840 (-1048575) e (by decide)
  (fun k hk=>by rw[Finset.mem_Ico] at hk;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (uji d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2400<=8800 by decide),
  <-Finset.sum_range_add_sum_Ico (uji d) (show 2232<=2400 by decide),z]
 unfold ant at t0 t1 t2 t3 t4
 dsimp[e,f,g,g0] at t0 t1 t2 t3 t4
 linarith only[t0,t1,t2,t3,t4]
end
section
abbrev utV (q d:ℕ):=rows 2200 1642 19589 q (height d)
theorem u8F (q d:ℕ) (lo:36<= d):
  (2:ℤ)*Fintype.card (utV q d)<= q*(0x6d6f642cc670900+0xbcdfb06eb725d0*(d:ℤ)):=by
 have E:Fintype.card (utV q d)=(∑ k∈Finset.range 19590,(8210-free 2200 1642 k)*height d k)*q:=by
  unfold utV rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (u88 d lo) (Nat.cast_nonneg (α:=ℤ) q)
 unfold uji at h
 linarith only[h]
def ue2 (lite:Bool) (d:ℕ):ℕ:=
 if lite then d else if d=0 then 0 else d
def ufI (lite:Bool):ℕ:=if lite then 1050 else 1642
end
section
theorem u1q (lite:Bool) (q d:ℕ) (lo:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (ufI lite) 19589 q (height (d+1)))<=
   q*(0x793d5f33b1e2ed0+0xbcdfb06eb725d0*(ue2 lite d:ℤ)):=by
 cases lite
 ·apply (u8F q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,Bool.false_eq_true,if_false,if_neg (show d≠0 by omega)]
  omega
 ·apply (price q (d+1) (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
  simp only[ue2,if_true]
  omega
private theorem ups (x a b u m W C:ℕ) (ax:a<=x) (xb:x<=b)
  (ha:a*m+W<=C+a*u) (hb:b*m+W<=C+b*u):
  x*m+W<=C+x*u:=by
 obtain h|h:=le_total m u
 ·have hh:=Nat.mul_le_mul_left (x-a) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m ax
  have hu:=Nat.mul_le_mul_right u ax
  omega
 ·have hh:=Nat.mul_le_mul_left (b-x) h
  rw[Nat.sub_mul,Nat.sub_mul] at hh
  have hm:=Nat.mul_le_mul_right m xb
  have hu:=Nat.mul_le_mul_right u xb
  omega
theorem u7L (a:ℕ) (al:a<=1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι-> K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<= q)
  (lo:36<= d) (hi:d<=10010) (nz:A≠0) (ad:A.natDegree<=371107)
  (sz:100000000000<= g.S.card) (room:0x38d7ea4c68000<= Fintype.card K)
  (hd:W+13028*2097152<=21840000000+385000000+13028*13000+13028*U.card)
  (hm:W+4000*2097152<=21600000000+380000000+4000*13000+4000*U.card)
  (low:1940000<= U.card) (hiU:U.card<=2097152) (wc:W<=21740000000+75000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=12990)
  (F:ContactPoly (Polynomial K)) (P:K-> K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:contactDeriv F=0)
  (pa:g.Passage A F x P t a B)
  (top:ℕ) (tt:top<=460092400*q):
  Travel (rows 2200 a 19589 q (height (d+1))) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.travel 460114800 2200 a 19589 1048575 W top 12990 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by omega) ?_ F P t fd df (by decide) (by omega) pa
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 12990-k<=13028 by omega) hiU
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (13028-k) low
 have loss:(13028-k)*U.card <= (12990-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 13028-k<=12990-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (13028-k) 4000 13028 U.card 2065700 W (21641740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 split
 ·have e:=ups (13028-k) 4000 10628 U.card 2065700 W (21641740000+380000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=ups (13028-k) 0 4000 U.card 2094152 W (21740000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear*-wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
theorem uAen (a:ℕ) (al:a<=1642) [Fintype K] {ι:Type} {q d:ℕ} (g:Graph K q d)
  (w W j h:ℕ) (B:K->ℕ) (A:K[X]) (x:ι↪K) (y:ι-> K[X]) (U:Finset ι) (yd:∀i,(y i).natDegree<= q)
  (lo:36<= d) (hi:d<=10010) (nz:A≠0) (ad:A.natDegree<=371107)
  (sz:7000000000<= g.S.card) (room:0x38d7ea4c68000<= Fintype.card K)
  (hd:W+13028*2097152<=21840000000+385000000+13028*13000+13028*U.card)
  (hm:W+4000*2097152<=21600000000+380000000+4000*13000+4000*U.card)
  (low:1940000<= U.card) (hiU:U.card<=2097152) (wc:W<=21740000000+75000000)
  (hw:w=1048575) (jh:j=19589) (hh:h=12990)
  (F:ContactPoly (Polynomial K)) (P:K-> K[X]) (t:K[X])
  (fd:F.natDegree<=1) (df:contactDeriv F=0)
  (pa:g.FVo A F x P t a B)
  (top:ℕ) (tt:top<=460092400*q):
  Travel (rows 2200 a 19589 q (height (d+1)) ⊕ Graph.qEi q d) F x y U g.S P t 2200 j w W top h B:=by
 subst j w h
 refine g.uDji 460114800 2200 a 19589 1048575 W top 12990 B A (height (d+1)) x y U yd
  ?_ nz ?_ ?_ (by have:=Graph.FNX d;omega) ?_ F P t fd df (by decide) (by omega) pa rfl rfl (by omega) (by decide) lo sz
 ·omega
 ·intro k hk
  have hc:=Nat.mul_le_mul (show 12990-k<=13028 by omega) hiU
  unfold height
  split_ifs<;>omega
 ·have:=Nat.mul_le_mul_right d sz
  omega
 intro k hk
 have n:=Nat.mul_le_mul_left (13028-k) low
 have loss:(13028-k)*U.card <= (12990-k)*U.card+79691776:=by
  have t:=Nat.mul_le_mul_right U.card (show 13028-k<=12990-k+38 by omega)
  rw [Nat.add_mul] at t
  omega
 unfold height
 split
 ·have e:=ups (13028-k) 4000 13028 U.card 2065700 W (21641740000+385000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hd])
  rw[mul_comm _ 2065700] at e
  omega
 split
 ·have e:=ups (13028-k) 4000 10628 U.card 2065700 W (21641740000+380000000)
   (by omega) (by omega) (by linarith only[hm]) (by linarith only[hm,hd])
  rw[mul_comm _ 2065700] at e
  omega
 ·have e:=ups (13028-k) 0 4000 U.card 2094152 W (21740000000+380000000)
   (by omega) (by omega) (by simp only[zero_mul,zero_add,add_zero];clear*-wc;omega) (by linarith only[hm])
  rw[mul_comm _ 2094152] at e
  omega
end
end ufN
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitRowShape68
section UnitCountShape68
namespace ProximityPrize.SubmissionBinaryLower.ub7
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
section
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority:=high) "X" =>Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
namespace Fixed
theorem uApx (f:ℕ->ℕ) (n k r a:ℕ) (size:8*n+k=8785) (bound:∀j∈Finset.range 19590,f j<=4400)
  (start:∀i<10805,f i=0)
  (mid:∀i<8*n,f (10805+i)=r*(i/8+1))
  (last:∀i< k,f (10805+(8*n+i))=a):
  (∑i∈Finset.range 19590,(4400-f i))+r*(4*n*(n+1))+k*a=19590*4400:=by
 have eq:(∑i∈Finset.range 19590,f i)=r*(4*n*(n+1))+k*a:=by
  rw[show 19590=10805+(8*n+k) by omega,Finset.sum_range_add,
   Finset.sum_eq_zero (s:=Finset.range 10805) (fun i hi=>start i (Finset.mem_range.mp hi)),
   zero_add,Finset.sum_range_add]
  congr 1
  ·rw[<-uApl,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i hi=>mid i (Finset.mem_range.mp hi))
  calc
   _ = ∑_∈Finset.range k,a:=Finset.sum_congr rfl (fun i hi=>last i (Finset.mem_range.mp hi))
   _=_:=by simp
 rw[add_assoc,<-eq,<-Finset.sum_add_distrib]
 calc
  _ = ∑_∈Finset.range 19590,(4400:ℕ):=Finset.sum_congr rfl (fun j hj=>Nat.sub_add_cancel (bound j hj))
  _=_:=by simp
theorem uAWS (d l:ℕ) (le:l<= d):
  Fintype.card (uru 2200 10789 d l)=63012400*(d-l)+58587264*l:=by
 have lo:(∑i∈Finset.range 19590,(4400-zqh 2200 10789 i))=63012400:=by
  have:=uApx (zqh 2200 10789) 879 1753 5 4400 (by decide)
   (by intros;unfold zqh wk4;omega)
   (by intros;unfold zqh wk4;omega) (by intros;unfold zqh wk4;omega)
   (by intros;unfold zqh wk4;omega)
  exact (show ∀u:ℕ,u+5*(4*879*(879+1))+1753*4400=19590*4400->u=63012400 by intro u;omega) _ this
 have hi:(∑i∈Finset.range 19590,(4400-zqg 2200 10789 i))=58587264:=by
  have:=uApx (zqg 2200 10789) 628 3761 7 4400 (by decide)
   (by intros;unfold zqg wk4;omega)
   (by intros;unfold zqg wk4;omega) (by intros;unfold zqg wk4;omega)
   (by intros;unfold zqg wk4;omega)
  exact (show ∀u:ℕ,u+7*(4*628*(628+1))+3761*4400=19590*4400->u=58587264 by intro u;omega) _ this
 unfold uru
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 let f:=fun k:ℕ=>2*2200*d-u6i 2200 10789 k d l
 rw[Fin.sum_univ_eq_sum_range f,<-lo,<-hi,Finset.sum_mul,Finset.sum_mul,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 unfold f u6i
 have E:zqh 2200 10789 i<= zqg 2200 10789 i/\zqg 2200 10789 i<=4400:=by
  unfold zqh zqg wk4;omega
 apply Nat.sub_eq_of_eq_add
 rw[show 2*2200=4400 by decide]
 zify [le,E.1,E.2,E.1.trans E.2]
 ring
theorem uAr3 (d:ℕ):Fintype.card (zmn 2200 10789 d)=64670522*d:=by
 unfold zmn
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin,<-Finset.sum_mul]
 apply congrArg (·*d)
 let f:=fun k:ℕ=>2*2200-urf 2200 10789 k
 rw[Fin.sum_univ_eq_sum_range f]
 change (∑k∈Finset.range (10790+(7480+(3+1317))),f k)=_
 rw[Finset.sum_range_add,Finset.sum_range_add,Finset.sum_range_add]
 have first:(∑k∈Finset.range 10790,f k)=10790*4400:=by
  calc
   _ = ∑_∈Finset.range 10790,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f urf uwe;omega
   _=_:=by simp
 have mid3:(∑k∈Finset.range 3,f (10790+(7480+k)))=4:=by
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold f urf uwe;omega
 have last:(∑k∈Finset.range 1317,f (10790+(7480+(3+k))))=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  unfold f urf uwe;omega
 have rest:(∑k∈Finset.range 7480,(f (10790+k)+(k+1)/2+(k+1-2216)/8))=7480*4400:=by
  calc
   _ = ∑_∈Finset.range 7480,4400:=Finset.sum_congr rfl fun k hk=>by
    replace hk:=Finset.mem_range.mp hk
    unfold f urf uwe;omega
   _=_:=by simp
 have ee:(∑k∈Finset.range 7480,(k+1-2216)/8)+3*658=4*658*658:=by
  rw[show 7480=2216+8*658 by decide,Finset.sum_range_add,Finset.sum_eq_zero (s:=Finset.range 2216)
   (by intro k hk;replace hk:=Finset.mem_range.mp hk;omega),zero_add]
  simp only[show ∀k,2216+k+1-2216=k+1 by intro k;omega]
  exact uAuJ 658
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib] at rest
 have tt:(∑k∈Finset.range 7480,(k+1)/2)=3740*3740:=xc0 3740
 omega
end Fixed
end
end
end ProximityPrize.SubmissionBinaryLower.ub7
end UnitCountShape68
section UnitTollShape68
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace uiv
section
def A48:ℕ:=1476820
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (L:ℕ):ℕ:=
 7200*A48+382*(regular f).card+5580*L+1400*(three f).card+12322*(U).card-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (U:Finset I) (i:I):ℕ:=
 if f.k i=0 then 0
 else if f.k i=1 then (if i∈U then 0 else 3600)
 else if f.k i=2 then (if i∈regular f then 3791 else 3600)
 else 4300
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 if i∈regular f then 191 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 2200:ℤ)*(T+1)-q*localMoment m 2200 -
  ((rankKerD (m-k) 2199:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 2199)
def uhE (q T H:ℕ) (n₀ n₁ n₃ nᵣ nₑ M:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 0 0 +
 (n₁:ℤ)*uc6 q T H 3600 1 +
 (nₑ:ℤ)*uc6 q T H 3600 2 +
 (nᵣ:ℤ)*uc6 q T H 3791 2 +
 (n₃:ℤ)*uc6 q T H 4300 3 +
 (M:ℤ)*(uc6 q T H 0 1-uc6 q T H 3600 1)
theorem un7 {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (U:Finset I) (u1:∀i∈U,f.k i=1) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
  (∑ i:I,uc6 q T H (ucC f U i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card:=by
 dsimp only
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
   uc6 q T H (ucC f U i) (f.k i) =
   (if i∈s0 then uc6 q T H 0 0 else 0) +
   (if i∈s1 then uc6 q T H 3600 1 else 0) +
   (if i∈s2e then uc6 q T H 3600 2 else 0) +
   (if i∈s2r then uc6 q T H 3791 2 else 0) +
   (if i∈s3 then uc6 q T H 4300 3 else 0) +
   (if i∈U then uc6 q T H 0 1-uc6 q T H 3600 1 else 0):=by
  intro i
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
  ·by_cases hr:i∈regular f<;>simp[s0,s1,s2e,s2r,s3,hki,hr,ucC,hj]
  ·have nr:=notreg (by decide);simp[s0,s1,s2e,s2r,s3,hki,nr,ucC,hj]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
end
section
theorem un6 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap: ∀ i,f.k i<=3) (wfLo:5242874<= f.WF) (wfHi:f.WF<=5613981)
  (L:ℕ) (Az:Finset I) (low:L<=(Az.filter fun i=>f.k i=0).card) (many:A48<= Az.card) (forced:three f ⊆ Az) (joint:U ⊆ Az)
  :
  ufJ f U L < ∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6390 (9761) (i∈U) else 2*ufg f i:=by
 have hsplit (i:I):
   ((if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6390 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
    (if i∈regular f then (382:ℤ) else 0) +
    (if i∈three f then (1400:ℤ) else 0) +
    (if i∈Az then (7200:ℤ)+(if f.k i=0 then 5580 else 0) else 0) +
    (if i∈U then (12322:ℤ) else 0):=by
  have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  by_cases hj:i∈U
  ·have hki:=u1 i hj
   have nr:=notreg (by omega)
   have hA:=joint hj
   simp[hA,nr,three,hki,ucC,ub7.fitted,hj]
  by_cases hA:i∈Az
  ·interval_cases hki:f.k i
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC,ub7.fitted,hj]
   ·by_cases hr:i∈regular f<;>simp[hA,hr,three,hki,ucC,ub7.fitted,hj]
   ·have nr:=notreg (by decide);simp[hA,nr,three,hki,ucC,ub7.fitted,hj]
  ·have n3:i ∉ three f:=fun h3=>hA (forced h3)
   by_cases hr:i∈regular f<;>simp[hA,hr,n3,ufg,hj]
 have hsum:((∑ i:I,if i∈Az then 2*ub7.fitted (f.k i) (ucC f U i) 6390 (9761) (i∈U) else 2*ufg f i:ℕ):ℤ) =
   382*((regular f).card:ℤ)+1400*((three f).card:ℤ)+7200*(Az.card:ℤ) +
   5580*((Az.filter fun i=>f.k i=0).card:ℤ)+12322*((U).card:ℤ):=by
  rw[Nat.cast_sum]
  simp only[hsplit,Finset.sum_add_distrib,<- Finset.sum_filter,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring
 apply Int.ofNat_lt.mp
 rw[hsum]
 unfold ufJ A48 at *
 omega
def uj2 (u₀ u₁:I->K) (q:ℕ) (S:Finset K) (P:K->K[X]) (Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=19589/\
  E.card<=2097152*(42*q)/\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=460092400*q)/\
  ubm Q wY<=24100000000/\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0)/\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=242000000)
def wtv (q:ℕ):CapWitness:=
 ⟨true,925,9824182012,157,138,428107,9502783636,(if q=1 then 19324868496 else 33899439717),0,0⟩
open ucb
theorem qaU {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I}
  (paid:uj2 u₀ u₁ q S P Az):
  FamilyPayment u₀ u₁ q S P Az (0x3f8f6dbbef4a0000*q):=by
 obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩:=paid
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az (0x3f8f6dbbe9541f00*q):=
  SliceTicket.lineOrder Q 3600 19589 (460092400*q) 24100000000 242000000
   (wtv q) (by rcases hq with rfl|rfl<;>decide +kernel) qn qd ht wt
   (fun z hz=>van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
   (fun z hz=>by
    have h:=deficit z (Finset.mem_sdiff.mp hz).1
    have ha:A48<= ubx.A:=by decide
    omega)
 refine ⟨E,1,fun _=>S \ E,fun _=>0x3f8f6dbbe9541f00*q,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases he:z∈E
  ·exact Finset.mem_union_left _ he
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
 ·rw[Fin.sum_univ_one];omega
end
section
private theorem uow:
  affineMoments 1048575 2200 10790 2201 =
   ![2423301,3554174800,0,0xd3d85373b6508,0x5559d3ff4aa006d2,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem FFU:
  affineMoments 1048575 2200 10790 10789 =
   ![21321195,126286549530,0,0x1d6741a79ad2cbe,0x343ea62f881fcf960e,0,0,0]:=by
 apply udB 1048575 2200 10790 2201 4294 0 2200 0 2201 0 0 (by decide) _ _ uow
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uox:
  affineMoments 1048575 2200 10790 10790 =
   ![21323395,126310285330,0,0x1d68abd579e15f2,0x3442602d7bb9e3d292,0,0,0]:=by
 rw[show (10790:ℕ)=10789+1 by decide,momentsNext,FFU]
 decide +kernel
private theorem uoy:
  moments 1048575 2200 10790 =
   (21323395,126310285330,0x1d68abd579e15f2,0x3442602d7bb9e3d292):=by
 rw[uj1,uox];rfl
private theorem uot:
  affineMoments 1048575 2199 10785 2200 =
   ![2421100,3549332600,0,0xd38e70a2a394c,0x553224abff102f32,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem FFA:
  affineMoments 1048575 2199 10785 10784 =
   ![21301608,126112152428,0,0x1d5cdc91b0b0154,0x3425fde5125bd22d4e,0,0,0]:=by
 apply udB 1048575 2199 10785 2200 4292 0 2199 0 2200 0 0 (by decide) _ _ uot
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uou:
  affineMoments 1048575 2199 10785 10785 =
   ![21303807,126135866444,0,0x1d5e466a77c4837,0x3429b691ce7f9c47ae,0,0,0]:=by
 rw[show (10785:ℕ)=10784+1 by decide,momentsNext,FFA]
 decide +kernel
private theorem uov:
  moments 1048575 2199 10785 =
   (21303807,126135866444,0x1d5e466a77c4837,0x3429b691ce7f9c47ae):=by
 rw[uj1,uou];rfl
theorem un8 (W q T:ℕ) (h:1048575*10789<= W) (r:q*10789<= T+1):
  (linearDimension 1048575 W 2200 q T 10789 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*21323395-q*126310285330) -
    (((T:ℤ)+1)*0x1d68abd579e15f2-q*0x3442602d7bb9e3d292):=by
 have ss:=ulF 1048575 W 2200 q T 10789 1 (by decide) (by decide) h r
 dsimp only at ss
 rw[uoy] at ss
 dsimp only at ss
 zify at ss
 linear_combination ss
theorem un5 (W WF q T H:ℕ) (hW:WF<= W) (hT:H<= T)
  (h:1048575*10784<= W-WF) (r:q*10784<= T-H+1):
  (linearDimension 1048575 (W-WF) 2199 q (T-H) 10784 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*21303807-q*126135866444) -
    (((T:ℤ)-H+1)*0x1d5e466a77c4837-q*0x3429b691ce7f9c47ae):=by
 have cs:=ulF 1048575 (W-WF) 2199 q (T-H) 10784 2 (by decide) (by decide) h r
 dsimp only at cs
 rw[uov] at cs
 dsimp only at cs
 zify [hW,hT] at cs
 linear_combination cs
end
section
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=460000000*q
 (n₀:ℤ)*20419245*((T:ℤ)+14980*H+1)+
 (dt:ℤ)*64670522*((T:ℤ)+2200*H+1)+
 ((dt:ℤ)*1100^2+(M:ℤ)*(10861^2-1100^2))*((T:ℤ)+21789*H+1)
def wee (q o d:ℕ):ℤ:=
 (q:ℤ)*(if 2<=o then (0x793d5f33b1e2ed0+0xbcdfb06eb725d0*d+2*(ub7.Graph.k76 d:ℤ)*(2*(ub7.Graph.k76 d:ℤ)+1)*(38000000000+460114800*d)) else 0x793d5f33b1e2ed0*o+0xbcdfb06eb725d0*d)
def ueB (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=460000000*q
 ((W+1)*(((T:ℤ)+1)*21323395-q*126310285330) -
  (((T:ℤ)+1)*0x1d68abd579e15f2-q*0x3442602d7bb9e3d292)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*21303807-q*126135866444) -
  (((T:ℤ)-H+1)*0x1d5e466a77c4837-q*0x3429b691ce7f9c47ae)) -
 2*(uhE q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1) +
  slot q H n₀ M dt)-wee q o d
end
section
theorem ulu:
  rankKerD 0 2200=0/\localMoment 0 2200=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ult:
  rankKerD 0 2199=0/\localMoment 0 2199=0:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulx:
  rankKerD 3600 2200=21585108100/\localMoment 3600 2200=69428241810650:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulw:
  rankKerD 3599 2199=21564228100/\localMoment 3599 2199=69338360023150:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulv:
  rankKerD 3598 2199=21550814999/\localMoment 3598 2199=69281394064652:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ulz:
  rankKerD 3791 2200=24229502336/\localMoment 3791 2200=80910975558910:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uly:
  rankKerD 3789 2199=24192537145/\localMoment 3789 2199=80746492755790:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ul1:
  rankKerD 4300 2200=32060643450/\localMoment 4300 2200=0x6afa168aa716:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem ul0:
  rankKerD 4297 2199=31999713047/\localMoment 4297 2199=0x6ab48e73a866:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
section
abbrev Data (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]):=
 ub7.wfu f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)
theorem u1k (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t)
  (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree<= t.natDegree)
  {β:ℕ} (bl:β<=1) (tight:β=0-> p.tight=true):
  (Fintype.card (p.Charge 2200 10789 (460000000*q+2200*mixed q f.F) 6390 9761):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)*(460000000*q+2200*mixed q f.F+1)
   <= slot q (mixed q f.F) (count f.k 0) U.card t.natDegree:=by
 let H:=mixed q f.F
 let T:=460000000*q
 have le:p.E.natDegree<= t.natDegree:=by omega
 have cap:(Fintype.card (ub7.Fixed.upc p.tight 2200 10789 t.natDegree p.E.natDegree):ℤ)+
   (1-(β:ℤ))*(1658000*t.natDegree+4425000*U.card)<=64670522*t.natDegree:=by
  rcases (show β=0\/β=1 by omega) with rfl|rfl
  ·rw[tight rfl]
   rw[show Fintype.card (ub7.Fixed.upc true 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2200 10789 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.uAWS _ _ le]
   omega
  cases p.tight with
  | false=>
   rw[show Fintype.card (ub7.Fixed.upc false 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.zmn 2200 10789 t.natDegree) by rfl,
    ub7.Fixed.uAr3]
   omega
  | true=>
   rw[show Fintype.card (ub7.Fixed.upc true 2200 10789 t.natDegree p.E.natDegree)=
    Fintype.card (ub7.Fixed.uru 2200 10789 t.natDegree p.E.natDegree) by rfl,
    ub7.Fixed.uAWS _ _ le]
   omega
 have pc:=mul_le_mul_of_nonneg_right cap
  (show (0:ℤ)<=460000000*q+2200*mixed q f.F+1 by positivity)
 unfold ub7.wfu.Charge
 rw[Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,ub7.Mandatory.count,
  Fintype.card_prod,ub7.Mandatory.count,Fintype.card_prod,zGW,Fintype.card_subtype]
 simp only[Fintype.card_fin]
 unfold slot count
 rw[ed] at dd
 have v:((p.D.natDegree:ℤ)+U.card)<= t.natDegree:=by omega
 have h:=mul_le_mul_of_nonneg_right v
  (show (0:ℤ)<=1100^2*((460000000:ℤ)*q+21789*H+1) by positivity)
 dsimp only[H] at h
 rw[show (6390*(6390+1)/2:ℕ)=20419245 by decide,show (2200/2:ℕ)=1100 by decide]
 push_cast
 rw[ed] at pc ⊢
 linarith only[h,pc]
end
section
noncomputable def weZ (U:Finset I) (L dt B:ℕ):=ufJ f U L+8800*dt+B
noncomputable def weo (U:Finset I) (L dt B:ℕ):=weZ f U L dt B +2200*(f.WF-1048574)
noncomputable def exceptional:=(Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f).card
theorem part (kcap:∀i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptional f=2097152:=by
 let exc2:=Finset.univ.filter fun i:I=>f.k i=2/\i ∉ regular f
 have h3eq:(three f).card=count f.k 3:=rfl
 have hpart:count f.k 0+count f.k 1+count f.k 3+(regular f).card+exc2.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i
   have hk:=kcap i
   have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   ·simp[notreg (by decide)]
   ·simp[notreg (by decide)]
   ·by_cases hr:i∈regular f<;>simp[hr]
   ·simp[notreg (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have hreg:(Finset.univ.filter fun i:I=>i∈regular f)=regular f:=by ext i;simp
  rw[hreg] at hs
  exact hs
 exact hpart
end
section
noncomputable def high:=Finset.univ.filter fun i:I=>f.k i=2
theorem floor (kcap:∀i,f.k i<=3):
  2097152=(high f).card+count f.k 0+count f.k 1+count f.k 3/\(high f).card<=2097152:=by
 refine ⟨?_,(Finset.card_le_univ _).trans BinaryLargeGap.index_card.le⟩
 have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
   (if f.k i=3 then 1 else 0)+(if f.k i=2 then 1 else 0)=1:=by
  have:=kcap i
  interval_cases v:f.k i<;>simp[v]
 have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>hp i)
 simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
  Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at h
 unfold high
 rw[show N=2097152 by decide] at h
 unfold count
 omega
theorem zWe (U:Finset I) (i:I) (hi:i∈high f):
  12990<= resultantOrder (ucC f U i) (f.k i) 2200:=by
 have h:f.k i=2:=(Finset.mem_filter.mp hi).2
 simp[ucC,resultantOrder,h]
 split_ifs<;>decide
def Toll (dt B:ℕ):Prop:=
 2200*(f.WF-5242874+4*count f.k 0+2*count f.k 1)+0*count f.k 0+8800*dt+B <=
  2200*(236160+2*count f.k 3)+242000000
theorem toll (wfLo:5242874<= f.WF) (kcap:∀i,f.k i<=3) (dt B:ℕ) (tl:Toll f dt B)
  (Az:Finset I) (many:A48<= Az.card) (forced:three f⊆Az):
  2200*G_val f.WF f.k Az+0*(count f.k 0:ℤ)+8800*dt+B<=242000000:=by
 let a i:=(Az.filter fun j=>f.k j=i).card
 have cnt (i:ℕ):a i<= count f.k i:=Finset.card_le_card fun j hj=>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
 have a3:count f.k 3<= a 3:=Finset.card_le_card fun i hi=>
  Finset.mem_filter.mpr ⟨forced hi,(Finset.mem_filter.mp hi).2⟩
 have x3:(Az.filter fun j=>3<= f.k j).card=a 3:=by
  unfold a
  apply congrArg Finset.card
  ext j
  simp only[Finset.mem_filter]
  exact and_congr_right fun _=>⟨fun h=>le_antisymm (kcap j) h,fun h=>h.ge⟩
 have hpart:a 0+a 1+a 2+a 3=Az.card:=by
  have hp (i:I):(if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0)+
    (if f.k i=2 then 1 else 0)+(if f.k i=3 then 1 else 0)=1:=by
   have:=kcap i
   interval_cases v:f.k i<;>simp[v]
  have h:=Finset.sum_congr (s₁:=Az) rfl (fun i (_:i∈Az)=>hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one] at h
  exact h
 unfold G_val
 rw[x3]
 have h0:=cnt 0
 have h1:=cnt 1
 unfold Toll at tl
 unfold A48 at many
 unfold a at h0 h1 a3 hpart ⊢
 rw[show wY-1=1048574 by decide]
 omega
end
end
end uiv
end ProximityPrize.SubmissionBinaryLower.ueX
end UnitTollShape68
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
theorem LinearJet.Pencil.zjd {D:ubN} (_s:ubh D) (A:Finset I)
  (sub:A⊆ugY D):loc A∣loc (ugY D):=by
 rw[<-pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 exact loc_factor i _ (sub hi)
namespace LinearJet.Pencil.Reduced.Equiv
open Twin
variable (u:v.Equiv w)
variable {U V:K[X]}
theorem uCch {D₀:ubN} {σ₀:ubh D₀} (a:Agree w u.z σ₀)
  {y:K} (hy:y∈u.V) {σ:ubh D} (b:Agree w y σ):
  (delta σ*p.r y*v.t)^4*ph σ₀ =
   (p.r u.z*v.t*delta σ₀)^4*(j.h u.z*p.form y σ.R (delta σ)):=by
 have pm:=u.jBx a hy b
 rw[qqg p (u.good y hy).mem b] at pm
 rw[qqg p u.hz.mem a]
 apply mul_left_cancel₀ (j.hn y (u.good y hy).mem)
 linear_combination -(j.h u.z)*pm
theorem uCck {D₀:ubN} {σ₀:ubh D₀} (a:Agree w u.z σ₀)
  {y:K} (hy:y∈u.V) {σ:ubh D} (b:Agree w y σ)
  (d:Twin σ₀) (h:f.H=loc (ugY D₀))
  (cop:IsCoprime (p.r u.z) (delta σ*p.r y*v.t))
  (hu:j.h u.z=U*V) (ur:U∣p.r u.z^98000):
  p.r u.z^12*U^7∣d.E*d.C0^2:=by
 let κ:=d.κ
 have mh:=d.mh
 have e:=congrArg (fun Q:K[X]=>op (D₀.gj 2) κ (Ndom*Q)) (u.uCch a hy b)
 rw[mul_left_comm Ndom,mul_left_comm Ndom ((p.r u.z*v.t*delta σ₀)^4),
  ukk _ _ _ _ (ufG _) (uku _),
  ukk _ _ _ _ (ufG _) (uku _),ph_op σ₀ _ mh] at e
 have ea:D₀.gj 2=V*j.A*U:=by rw[<-a.a,j.ea _ u.hz.mem,hu];ring
 let J:=Ndom*(V*p.form y σ.R (delta σ))
 have p0:op (D₀.gj 2) κ (Ndom*(j.h u.z*p.form y σ.R (delta σ)))=
   U^3*op (V*j.A) κ J:=by
  rw[ea,hu,show Ndom*(U*V*p.form y σ.R (delta σ))=U*J by unfold J;ring,
   udK.Square.VQ1]
 rw[p0] at e
 have c:IsCoprime U (delta σ*p.r y*v.t):=cop.pow_left.of_isCoprime_of_dvd_left ur
 have div:p.r u.z^4*U^3*(delta σ₀)^2∣OpSite σ₀ κ*(delta σ*p.r y*v.t)^4:=by
  refine ⟨v.t^4*op (V*j.A) κ J,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH σ₀))
  linear_combination e
 have rd:p.r u.z^8*U^4∣(delta σ₀*loc (ueL σ₀)^2*loc (off σ₀)^4*d.C0)^2:=by
  rw[<-d.ck,add_pow_char _ _ 2,mul_pow,d.p2,d.q2,d.r2,<-a.a,<-a.b,<-a.c]
  refine dvd_trans ?_ (p.xWd u.z u.hz.mem)
  rw[mul_pow,<-pow_mul,hu,mul_pow]
  refine ⟨V^4,?_⟩
  ring
 have cg:=u.hz.cop
 rw[h] at cg
 have g:IsCoprime (p.r u.z) (loc (ueL σ₀)):=
  cg.of_isCoprime_of_dvd_right (zjd σ₀ _ (fun i hi=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have o:IsCoprime (p.r u.z) (loc (off σ₀)):=
  cg.of_isCoprime_of_dvd_right (zjd σ₀ _ (fun i hi=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have co:IsCoprime (p.r u.z) (loc (ueL σ₀)^8*loc (off σ₀)^8):=
  g.pow_right.mul_right o.pow_right
 have cu:IsCoprime U (loc (ueL σ₀)^8*loc (off σ₀)^8):=
  co.pow_left.of_isCoprime_of_dvd_left ur
 apply (co.pow_left.mul_left cu.pow_left).dvd_of_dvd_mul_left
 apply (show IsCoprime (p.r u.z^12*U^7) ((delta σ*p.r y*v.t)^4)
  from cop.pow.mul_left c.pow).dvd_of_dvd_mul_right
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 (uiH σ₀))).mp
 have dm:=mul_dvd_mul div rd
 rw[show OpSite σ₀ κ=loc (ueL σ₀)^4*d.E from d.oe] at dm
 convert dm using 1<;>ring
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:ubh D} {t:K[X]}
theorem VKY {t h H M:K[X]} (tn:t≠0) (ht:h∣t) (cp:IsCoprime t H) (F:K[X])
  (pm:t∣H*M+h*F):∀v:K[X],t=h*v-> ∃m:K[X],M=h*m/\v∣H*m+F:=by
 intro v hv
 have hn:=ne_zero_of_dvd_ne_zero tn ht
 have hm:=(cp.of_isCoprime_of_dvd_left ht).dvd_of_dvd_mul_left
  ((dvd_add_left (dvd_mul_right h F)).mp (ht.trans pm))
 obtain ⟨m,e⟩:=hm
 refine ⟨m,e,(mul_dvd_mul_iff_left hn).mp ?_⟩
 rw[<-hv,mul_add,mul_left_comm h H m,<-e]
 exact pm
theorem u7n (A B F l h v m n:K[X]):
  mix A B F (h*v*l) (h*m) (h*n)=h^2*mix A B F (v*l) m n:=by unfold mix;ring
theorem uCWc (t h A B F l m n N κ H L₀:K[X]) (tn:t≠0) (ht:h∣t)
  (cp:IsCoprime t H)
  (pa:t^2∣(t*H*(h*A)).derivative) (pb:t^2∣(t*H*(h*B)).derivative)
  (pc:t^2∣(t*H*(h*F)).derivative)
  (pm:t∣H*m+L₀*(h*F)) (pn:t∣H*n+L₀*(h*B)) (pz:t∣L₀*(h*A)):
  let a:=t^4*(h*A)
  let b:=t^2*(h*B)
  let c:=h*F
  t^18*h^5∣op a κ (N*(b*mix a b c l (t*m) (t^3*n)+c*base a b c)):=by
 dsimp only
 rw[ztc,zwh]
 let J:=N*h^2*(B*mix A B F (t*l) m n+h^2*F*base A B F)
 have e:N*(t^2*(h*B)*(t^6*h^2*mix A B F (t*l) m n)+h*F*(t^8*h^4*base A B F)) =
   (t^2)^4*(h*J):=by unfold J;ring
 rw[e,LinearJet.Pencil.Reduced.Equiv.qEV,ukk _ _ _
  _ (ufG _) (uku _),mul_comm h A,udK.Square.VQ1]
 have hn:=ne_zero_of_dvd_ne_zero tn ht
 obtain ⟨v,hv⟩:=ht
 have vt:v∣t:=⟨h,by rw[hv,mul_comm]⟩
 have vn:=ne_zero_of_dvd_ne_zero tn vt
 have cv:=cp.of_isCoprime_of_dvd_left vt
 have cut (X₀:K[X]) (p:t^2∣(t*H*(h*X₀)).derivative):
   v^2∣(v*H*X₀).derivative:=by
  rw[show t*H*(h*X₀)=h^2*(v*H*X₀) by rw[hv];ring,
   derivative_mul,uc9,zero_mul,zero_add,hv,mul_pow] at p
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp p
 have db:=uA2b vn cv (cut A pa) (cut B pb) (cut F pc)
 rw[mul_left_comm L₀ h] at pm pn pz
 obtain ⟨m₀,hm,pm₀⟩:=VKY (h:=h) tn ⟨v,hv⟩ cp (L₀*F) pm v hv
 obtain ⟨n₀,hn₀,pn₀⟩:=VKY (h:=h) tn ⟨v,hv⟩ cp (L₀*B) pn v hv
 rw[hv] at pz
 have dm:=uAhc (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
  pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
 let J₀:=N*(B*mix A B F (v*l) m₀ n₀+F*base A B F)
 have je:J=h^4*J₀:=by unfold J J₀;rw[hm,hn₀,hv,u7n];ring
 have dv:v^2∣A*J₀:=by
  unfold J₀
  rw[mul_left_comm A,mul_add,mul_left_comm A B]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right dm _)
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)) _
 obtain ⟨W,hw⟩:=uCQ7 κ vn cv (cut A pa) dv
 exact ⟨W,by rw[je,ukk _ _ _ _ (ufG _) (uku _),hw,hv];ring⟩
open ucD.uc3
open ugW ucD ufC
theorem Xbc (tp:uh7 D t) (ct:ChartNative47 D):
  ∃r:K[X],r=EuclideanDomain.gcd t (D.gj 0)/\r∣t/\ucL D t <= r.natDegree/\r∣D.gj 0/\
   ∀x:K[X],t∣(x*D.gj 0).derivative-> r∣x:=by
 let r:=EuclideanDomain.gcd t (D.gj 0)
 have rt:r∣t:=EuclideanDomain.gcd_dvd_left _ _
 have rc:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
 have cop:IsCoprime r (D.gj 0).derivative:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x r=0
  ·right
   have van {p:K[X]} (rp:r∣p):zmap x p=0:=by obtain ⟨w,rfl⟩:=rp;rw[map_mul,h,zero_mul]
   have ht:=van rt
   refine Fgc ct x ?_ ?_ (van rc) ?_ ?_ (van (rt.trans m1))
    (van (rt.trans ((dvd_pow_self _ (by decide:3≠0)).trans m2)))
   ·rw[ea,map_mul,map_pow,ht];simp
   ·rw[eb,map_mul,map_pow,ht];simp
   ·rw[ea,derivative_mul,ufG,zero_mul,zero_add,map_mul,map_pow,ht];simp
   ·rw[eb,derivative_mul,uc9,zero_mul,zero_add,map_mul,map_pow,ht];simp
  exact .inl h
 refine ⟨r,rfl,rt,?_,rc,?_⟩
 ·let A:=Finset.univ.filter fun i=>D.k i=1/\t.eval (BinaryIRSProfile.domain i)=0
  have jn:ucL D t=(loc A).natDegree:=(loc_deg A).symm
  rw[jn]
  apply natDegree_le_of_dvd _ (ne_zero_of_dvd_ne_zero tp.tn rt)
  rw[<-pow_one (loc A)]
  apply umV
  intro i hi
  obtain ⟨_,hk,hx⟩:=Finset.mem_filter.mp hi
  rw[pow_one]
  apply EuclideanDomain.dvd_gcd
  ·exact dvd_iff_isRoot.mpr hx
  have h:=uqS (D:=D) i
  rw[hk,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at h
  have e:=(dvd_iff_isRoot.mp h)
  simp only[IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 ·intro x dx
  rw[derivative_mul] at dx
  apply cop.dvd_of_dvd_mul_right
  exact (dvd_add_right (dvd_mul_of_dvd_right rc x.derivative)).mp (rt.trans dx)
theorem uBdk (f:Twin s) (fc:f.C0.derivative=0) (tp:uh7 D t) (jet:wsq D t) (ct:ChartNative47 D):
  ∃r:K[X],r=EuclideanDomain.gcd t (D.gj 0)/\r∣t/\ucL D t <= r.natDegree/\
   t^18*r^5∣f.E*f.C0^2:=by
 obtain ⟨r,re,rt,rd,rc,rp⟩:=Xbc tp ct
 refine ⟨r,re,rt,rd,?_⟩
 have cp:=zbe tp
 have cg:IsCoprime t (loc (ueL s)):=cp.of_isCoprime_of_dvd_right
  (LinearJet.Pencil.zjd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
 have co:IsCoprime t (loc (off s)):=cp.of_isCoprime_of_dvd_right
  (LinearJet.Pencil.zjd s _ (fun i hi=>Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
 have cc:IsCoprime t (loc (ueL s)^8*loc (off s)^8):=cg.pow_right.mul_right co.pow_right
 have cr:=cc.of_isCoprime_of_dvd_left rt
 apply (cc.pow_left.mul_left cr.pow_left).dvd_of_dvd_mul_left
 rw[<-qBn f fc]
 obtain ⟨A,B,m,n,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=jet
 obtain ⟨X₁,h1⟩:=rp _ (uw3 tp.tn cH pa pc)
 obtain ⟨X₂,h2⟩:=rp _ (uw3 tp.tn cH pb pc)
 obtain ⟨X₃,h3⟩:=rc
 rw[ha,hb,h1,h2,h3,em,en]
 rw[h1] at pa pz
 rw[h2] at pb pn
 rw[h3] at pc pm
 exact uCWc _ _ _ _ _ _ _ _ _ _ _ _ tp.tn rt cH pa pb pc pm pn pz
end
end uhr
end
section
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
section
def zHC (D:ubN) (t R V S A B m e y0:K[X]):Fin 7-> K[X]:=
 let H:=R*V
 let L:=R*S.derivative+R.derivative*S
 let c:=D.gj 0
 ![t^2*H*(Mi D 0+c.derivative*y0),(t*H*c).derivative,t*(H*(m+t*B.derivative*y0)+L*c),
  (t*H*B).derivative,t*(H*(e+t*A.derivative*y0)+L*B),(t*H*A).derivative,t*(L*A)]
theorem qZX (D:ubN) (t R V S A B m e y0:K[X]) (a b:Fin 7-> K[X]) (i:Fin 7):
  let H:=R*V
  let u:=a i
  let n:=b i
  (projVandermonde a b i ⬝ᵥ zHC D t R V S A B m e y0) =
   (projVandermonde a b i ⬝ᵥ qhB t R V S A B (D.gj 0) m e)+
   t^2*H*n^2*(Mi D 0*n^4+y0*zp7 A.derivative B.derivative (D.gj 0).derivative u n):=by
 norm_num[zHC,qhB,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,zp7]
<;>ring
def plain (D:ubN) (t A B m e u n:K[X]):=
  Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
  t*n*u*(zp7 A.derivative B.derivative (D.gj 0).derivative u n)+
   (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*zp7 A B (D.gj 0) u n
theorem zAO (D:ubN) (t A B m e u n:K[X])
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e):
  liftC D u (n*t)=t^4*plain D t A B m e u n:=by
 simp only[plain,liftC,wnC,weI,pa,pb,pm,pe,derivative_mul,ufG,uc9]
 unfold zp7
 ring
theorem ja3 (D:ubN) (t R V S A B m e y0 h:K[X]) (a b:Fin 7-> K[X]) (i:Fin 7)
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:t^6*h∣liftC D (a i) (b i*t))
  (xa:h∣A) (xb:h∣B) (xc:h∣D.gj 0)
  (da:t*h∣(t*A).derivative) (db:t*h∣(t*B).derivative) (dc:t*h∣(t*D.gj 0).derivative)
  (xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*(b i*y0)) (ne:b i=R+xx*S):
  t^2*h∣(projVandermonde a b i ⬝ᵥ zHC D t R V S A B m e y0):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 let W:=n*y0
 have H:=qWo t R V S W xx u n sl ue ne
 have d:h∣zp7 A B (D.gj 0) u n:=
  dvd_add (dvd_add (dvd_mul_of_dvd_left xa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xb _) _))
   (dvd_mul_of_dvd_left xc _)
 have f:t*h∣t.derivative*zp7 A B (D.gj 0) u n+
   t*zp7 A.derivative B.derivative (D.gj 0).derivative u n:=by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left da (u^4))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
   (dvd_mul_of_dvd_left dc (n^4)) using 1
  simp only[derivative_mul,zp7];ring
 rw[zAO D _ _ _ _ _ _ _ pa pb pm pe,
  show t^6*h=t^4*(t^2*h) by ring] at graph
 obtain ⟨K₀,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 tn)).mp graph
 obtain ⟨K₁,h₁⟩:=d
 obtain ⟨K₂,h₂⟩:=f
 rw[qZX,wz0]
 refine ⟨R*V*K₀-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*K₁-R*n^2*V*y0*K₂,?_⟩
 dsimp only[L,u,n,W,plain] at *
 linear_combination R*V*h₀-(zp7 A B (D.gj 0) (a i) (b i))*H-
  t^2*(R*S.derivative+R.derivative*S)*(b i*y0)*(a i)*h₁-
  t^2*R*(b i)*(V.derivative*(b i*y0)+V*(b i*y0).derivative)*h₁-
  t*R*(b i)^2*V*y0*h₂+
  t^2*R*V*(b i)^2*y0*zp7 A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem uCV2 (D:ubN) (t R V S A B m e y0 h:K[X]) (a b:Fin 7-> K[X]) (i:Fin 7)
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:t^6*h∣liftC D (a i) (b i*t))
  (xa:h∣A) (xb:h∣B) (xc:h∣D.gj 0)
  (da:t*h∣(t*A).derivative) (db:t*h∣(t*B).derivative) (dc:t*h∣(t*D.gj 0).derivative)
  (dc0:t∣t.derivative*D.gj 0) (da0:t∣t.derivative*A) (db0:t∣t.derivative*B)
  (Q xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*(b i*y0+h*Q)) (ne:b i=R+xx*S):
  t^2*h∣(projVandermonde a b i ⬝ᵥ zHC D t R V S A B m e y0):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 let W:=n*y0+h*Q
 have H:=qWo t R V S W xx u n sl ue ne
 have d:h∣zp7 A B (D.gj 0) u n:=
  dvd_add (dvd_add (dvd_mul_of_dvd_left xa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xb _) _))
   (dvd_mul_of_dvd_left xc _)
 have d0:t∣t.derivative*zp7 A B (D.gj 0) u n:=by
  simp only[zp7,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left da0 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db0 _) _))
   (dvd_mul_of_dvd_left dc0 _)
 have f:t*h∣t.derivative*zp7 A B (D.gj 0) u n+
   t*zp7 A.derivative B.derivative (D.gj 0).derivative u n:=by
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left da (u^4))
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
   (dvd_mul_of_dvd_left dc (n^4)) using 1
  simp only[derivative_mul,zp7];ring
 rw[zAO D _ _ _ _ _ _ _ pa pb pm pe,
  show t^6*h=t^4*(t^2*h) by ring] at graph
 obtain ⟨K₀,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 tn)).mp graph
 obtain ⟨K₁,h₁⟩:=d
 obtain ⟨K₂,h₂⟩:=f
 obtain ⟨K₃,h₃⟩:=d0
 rw[qZX,wz0]
 refine ⟨R*V*K₀-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*K₁-R*n^2*V*y0*K₂-R*n*V*Q*K₃,?_⟩
 dsimp only[L,u,n,W,plain] at *
 linear_combination R*V*h₀-(zp7 A B (D.gj 0) (a i) (b i))*H-
  t^2*(R*S.derivative+R.derivative*S)*(b i*y0+h*Q)*(a i)*h₁-
  t^2*R*(b i)*(V.derivative*(b i*y0+h*Q)+V*(b i*y0+h*Q).derivative)*h₁-
  t*R*(b i)^2*V*y0*h₂-t*R*(b i)*V*h*Q*h₃+
  t^2*R*V*(b i)^2*y0*zp7 A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
end T47
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
section
def wpw (u:v.Equiv w) (i:I) (y:K) (a b:I-> K):=p.r u.z*v.t*C (a i+y^q*b i)+v.u u.z y
theorem xwr (pa:udK.ueG S 84 f.a) (α:K):
  ∃T:Finset K,T⊆u.V/\7<= T.card/\
   ∀y∈T,¬(X-C α)^(rootMultiplicity α (j.h u.z)+1)∣j.h y:=by
 let V:=u.V.filter (fun y=>(X-C α)^(rootMultiplicity α (j.h u.z)+1)∣j.h y)
 have vs:V⊆S:=fun y hy=>(u.good _ (Finset.mem_filter.mp hy).1).mem
 have sm:V.card<=84:=by
  by_contra! h
  let m:=rootMultiplicity α (j.h u.z)+1
  have dt:(X-C α)^m*j.A∣f.a u.z:=by
   rw[pa.interpolate vs h _ u.hz.mem]
   apply Finset.dvd_sum
   intro y hy
   rw[j.ea _ (vs hy)]
   exact dvd_mul_of_dvd_right (mul_dvd_mul (Finset.mem_filter.mp hy).2 (dvd_refl _)) _
  rw[j.ea _ u.hz.mem] at dt
  have d:=(le_rootMultiplicity_iff (j.hn u.z u.hz.mem)).mpr
   ((mul_dvd_mul_iff_right j.an).mp dt)
  exact Nat.not_succ_le_self _ d
 refine ⟨u.V\V,Finset.sdiff_subset,?_,?_⟩
 ·have:=u.size
  have:=Finset.card_le_card_sdiff_add_card (s:=u.V) (t:=V)
  omega
 ·intro y hy z
  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,z⟩)
theorem qWI (Z₁ F₁ h r l t P₀:K[X]) (α:K)
  (xn:h≠0) (rn:r≠0) (ln:l≠0) (tn:t≠0)
  (eq:h^2*((r*t*(l*t))^6*F₁)=h*r*(P₀*l)*l^4*t^6*Z₁)
  (ef:X-C α∣F₁) (ef0:t^6∣Z₁)
  (lo:¬(X-C α)^(rootMultiplicity α h+1)∣P₀):
  t^6*(X-C α)∣Z₁:=by
 let k:=X-C α
 have e:P₀*Z₁=t^6*(h*r^5*l*F₁):=by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero xn rn) (mul_ne_zero (pow_ne_zero 5 ln) (pow_ne_zero 6 tn)))
  linear_combination -eq
 obtain ⟨Q,hq⟩:=ef0
 rw[hq,mul_left_comm P₀] at e
 have div:(X-C α)^(rootMultiplicity α h+1)∣P₀*Q:=by
  rw[mul_left_cancel₀ (pow_ne_zero 6 tn) e,pow_succ]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd h α) _) _) ef
 rw[hq]
 apply mul_dvd_mul (dvd_refl _)
 by_contra ng
 exact lo (((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ng).pow_left.dvd_of_dvd_mul_right div)
theorem qFv (D:ubN) (t A B m e u n r:K[X])
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (g:liftC D u (n*t)=0)
  (da:t∣t.derivative*A) (db:t∣t.derivative*B) (dc:t∣t.derivative*D.gj 0):
  t^6∣liftC D (u+t*r) (n*t):=by
 rw[T47.zAO D _ _ _ _ _ _ _ pa pb pm pe] at g ⊢
 have gz:=(mul_eq_zero.mp g).resolve_left (pow_ne_zero 4 tn)
 rw[show t^6=t^4*t^2 by ring]
 apply mul_dvd_mul (dvd_refl _)
 let f:=T47.zp7 A B (D.gj 0) u n
 let e1:=T47.zp7 A.derivative B.derivative (D.gj 0).derivative u n
 have d:t∣t.derivative*f:=by
  simp only[f,T47.zp7,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
   (dvd_mul_of_dvd_left dc _)
 obtain ⟨K₀,h₀⟩:=d
 let Z0:=t.derivative*n*u+t*(n.derivative*u+n*u.derivative)
 let Z1:=n.derivative*r+n*r.derivative
 refine ⟨t*n^4*m*r^2+t^3*n^2*e*r^4+
  n*r*e1+t*n*(u+t*r)*(A.derivative*t^2*r^4+B.derivative*r^2*n^2)+
  Z1*f+(Z0+t^2*Z1)*(A*t^2*r^4+B*r^2*n^2),?_⟩
 simp only[T47.plain,derivative_add,derivative_mul (f:=t),add_pow_char _ _ 2,
  show (u+t*r)^4=u^4+(t*r)^4 by rw[show 4=2*2 from rfl,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul],
  f,T47.zp7,e1,Z0,Z1] at *
 linear_combination gz+t*t.derivative*n*r*
  ((A*u^4+B*u^2*n^2+D.gj 0*n^4)+t^2*(A*t^2*r^4+B*r^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem uDGp (x:Pin f w g P Az) (y:K) (hy:y∈S) (i:I) (hk:g.k i=1):
  X-C (BinaryIRSProfile.domain i)∣p.con w y (C (u₀ i+y^q*u₁ i)) 1:=by
 let d:=x.d y hy
 rw[x.cform p y hy,xgK,derivative_C,zero_mul,add_zero,<-d.received i]
 have h:=ujA.u7s (D:=d.D) i 0 (Or.inl rfl)
 rw[d.orders,hk,coeff_zero_eq_eval_zero,taylor_eval,zero_add] at h
 exact (dvd_pow_self _ (by decide:2*1-0≠0)).trans h
theorem uCbd (x:Pin f w g P Az) (rt:IsCoprime (p.r u.z) v.t) (hq:q=1\/q=2)
  (i:I) (hk:g.k i=1) {y:K} (hy:y∈u.V)
  (lo:¬(X-C (BinaryIRSProfile.domain i))^(rootMultiplicity (BinaryIRSProfile.domain i) (j.h u.z)+1)∣j.h y):
  v.t^6*(X-C (BinaryIRSProfile.domain i))∣liftC (x.d u.z u.hz.mem).D (u.wpw i y u₀ u₁) (p.r y*v.t):=by
 let T:=C (u₀ i+y^q*u₁ i)
 have he:=u.pull y hy (u.wpw i y u₀ u₁) (u.denom y)
 have d:u.wpw i y u₀ u₁=p.r u.z*v.t*T+v.u u.z y:=rfl
 rw[d,u.down y T,show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw[mul_one];rfl,
  p.zmp,<-d,x.cform p u.z u.hz.mem] at he
 refine qWI _ _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) u.hz.rn (u.good y hy).rn v.tn
  he (uDGp (p:=p) x y (u.good y hy).mem i hk) ?_ lo
 obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.VIu x hq rt
 rw[x.m2 _ u.hz.mem] at pe
 rw[x.m1 _ u.hz.mem] at pm
 rw[x.c _ u.hz.mem] at dc
 rw[show u.wpw i y u₀ u₁=u.numer y+v.t*(p.r u.z*(T-w.P y)) by rw[d,numer];ring]
 exact qFv _ _ _ _ _ _ _ _ _ ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb)
  pm pe v.tn ((x.cform p u.z u.hz.mem _ _).symm.trans (u.wvz x hy)) da db dc
theorem uCbb (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t)
  (i:I) (a b:I-> K) {y z:K} (ne:y≠z):
  IsCoprime v.t (u.wpw i y a b*p.r z-u.wpw i z a b*p.r y):=by
 have e:u.wpw i y a b*p.r z-u.wpw i z a b*p.r y=
  (u.numer y*p.r z-u.numer z*p.r y)+v.t*(p.r u.z*
   ((C (a i+y^q*b i)-w.P y)*p.r z-(C (a i+z^q*b i)-w.P z)*p.r y)):=by
  simp only[wpw,numer];ring
 rw[e]
 exact (u.ncomp hq rt ne).add_mul_left_right _
theorem uCbc (i:I) (a b:I-> K) (y:K):
  u.wpw i y a b=(C (u.z^q)+C (y^q))*(v.V+
   v.t*(p.r u.z*C (b i)+p.r₁*C (a i+u.z^q*b i)))+v.t*(p.r y*C (a i+u.z^q*b i)):=by
 simp only[wpw,Pencil.r,Reduced.u,LinearJet.x,map_add,map_mul]
 linear_combination -(p.r₀*C (u.z^q)*C (b i)+C (u.z^q)*p.r₁*C (y^q)*C (b i)+C (u.z^q)^2*p.r₁*C (b i)+p.r₁*C (a i)*C (y^q))*v.t*CharTwo.two_eq_zero (R:=K[X])
end
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
open ucb ucZ ucK ubw
open ucD
open ucD ube
structure wlA (D:ubN) (t h:K[X]) where
 A:K[X]
 B:K[X]
 m:K[X]
 n:K[X]
 H:K[X]
 L0:K[X]
 y:K[X]
 ea:D.gj 2=t^4*A
 eb:D.gj 1=t^2*B
 em:ubr.Mi D 1=t*m
 en:ubr.Mi D 2=t^3*n
 hc:IsCoprime t H
 ld:L0.derivative=0
 yd:y.derivative=0
 pa:t^2*h∣(t*H*A).derivative
 pb:t^2*h∣(t*H*B).derivative
 pc:t^2*h∣(t*H*D.gj 0).derivative
 pl:h∣ubr.Mi D 0+(D.gj 0).derivative*y
 pm:t*h∣H*(m+t*B.derivative*y)+L0*D.gj 0
 pn:t*h∣H*(n+t*A.derivative*y)+L0*B
 pz:t*h∣L0*A
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open uhr
theorem xiL (x:Pin f w g P Az) (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t) (pa:udK.ueG S 84 f.a)
  (tp:uh7 (x.d u.z u.hz.mem).D v.t) (i:I) (hk:g.k i=1) (ht:v.t.eval (BinaryIRSProfile.domain i)=0):
  Nonempty (wlA (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))):=by
 let d:=x.d u.z u.hz.mem
 let h:=X-C (BinaryIRSProfile.domain i)
 have th:h∣v.t:=dvd_iff_isRoot.mpr ht
 obtain ⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.zCz x hq rt
 obtain ⟨r,re,rr,_,rc,rp⟩:=Xbc tp (x.chart _ _)
 have xc:h∣d.D.gj 0:=by
  have q0:=uqS (D:=d.D) i
  rw[d.orders,hk,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at q0
  have e:=dvd_iff_isRoot.mp q0
  simp only[IsRoot,eval_add,eval_mul,eval_pow,ht,zero_pow (by decide:(4:ℕ)≠0),
   zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
  exact dvd_iff_isRoot.mpr e
 have hr:h∣r:=by rw[re];exact EuclideanDomain.dvd_gcd th xc
 have xa:=hr.trans (rp _ (uw3 v.tn cH da dc))
 have xb:=hr.trans (rp _ (uw3 v.tn cH db dc))
 have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
  rw[show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
  apply (cH.mul_left (cH.of_isCoprime_of_dvd_left th)).dvd_of_dvd_mul_left
  exact (dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
   ((show v.t*h∣v.t^2 by rw[pow_two];exact mul_dvd_mul (dvd_refl _) th).trans q)
 obtain ⟨U,sub,sz,lo⟩:=u.xwr pa (BinaryIRSProfile.domain i)
 let a:Fin 7 ↪ ↥U:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm.toEmbedding
 let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.wpw i (z l) u₀ u₁
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (k l:Fin 7) (hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.uCbb hq rt i u₀ u₁ (y:=z l) (z:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left th)
 let R:=p.r u.z
 let y:=C (u₀ i+u.z^q*u₁ i)
 let W:=v.V+v.t*(R*C (u₁ i)+p.r₁*y)
 have WC:IsCoprime v.t (R*W):=rt.symm.mul_right (v.cop.add_mul_left_right _)
 have ok (k:Fin 7):=T47.ja3 d.D v.t R W p.r₁ A B M E y h m n k ea eb pm pe v.tn
  (u.uCbd x rt hq i hk (sub (a k).property) (lo _ (a k).property))
  xa xb xc (tr _ xa da) (tr _ xb db) (tr _ xc dc)
  (C (u.z^q)+C ((z k)^q)) (by simp only[map_add,derivative_C,zero_add]) (u.uCbc i u₀ u₁ (z k))
  (by unfold n R Pencil.r LinearJet.x;linear_combination -C (u.z^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have sols:=T47.solve m n _ _ cop ok
 have one (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-mul_assoc,<-pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*y:=by
  apply (WC.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
  rw[<-mul_assoc];exact sols 0
 have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
  rw[<-add_comm (R.derivative*p.r₁),<-derivative_mul,ukK]
 exact ⟨⟨A,B,M,E,R*W,_,y,ea,eb,pm,pe,WC,ld,derivative_C,
  sols 5,sols 3,sols 1,zero,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩⟩
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
open ubr ube
namespace uhr
noncomputable section
set_option maxHeartbeats 2600000
variable {s:ubh D} {t:K[X]}
section
theorem zgE {τ H a b:K[X]} (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative):τ∣(a*b).derivative:=by
 apply cp.dvd_of_dvd_mul_left
 rw[show H*(a*b).derivative =
   b*(H*a).derivative+a*(H*b).derivative by
  simp only[derivative_mul]
  linear_combination -(H.derivative*a*b)*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pb _)
theorem zUu {τ H a b c:K[X]} (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative) (pc:τ∣(H*c).derivative):
  τ^2∣base a b c:=by
 exact dvd_add (pow_dvd_pow_of_dvd (zgE cp pa pc) 2)
  (by rw[pow_two];exact mul_dvd_mul (zgE cp pa pb) (zgE cp pb pc))
theorem uDjB {τ H a J:K[X]} (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pj:τ^2∣a*J):τ^2∣a.derivative^2*J:=by
 have cy:IsCoprime (τ^2) (H^2):=cp.pow_left.pow_right
 apply cy.dvd_of_dvd_mul_left
 rw[show H^2*(a.derivative^2*J)=(H*a).derivative^2*J+H.derivative^2*a*(a*J) by
  rw[derivative_mul,add_pow_char _ _ 2]
  linear_combination -(H.derivative^2*a^2*J)*CharTwo.two_eq_zero (R:=K[X])]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pa 2) _) (dvd_mul_of_dvd_right pj _)
theorem xLH {τ H a h M κ J:K[X]} (tn:τ≠0) (td:τ.derivative=0)
  (mh:hasseDeriv 2 M=κ*M.derivative) (mn:h∣M) (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pj:τ^2∣a*J) (dj:τ^2*h∣a*(a*J).derivative):
  τ^2*h∣op a κ (M*J):=by
 rw[udK.Square.qkj,mul_left_comm a M]
 have k:L κ M=0:=by unfold L;rw[mh,CharTwo.add_self_eq_zero]
 have k2:L κ (τ^2)=0:=by unfold L;rw[ulk,td,uc9];simp
 have f:=uDjB cp pa pj
 obtain ⟨U,eu⟩:=pj
 have u:h∣a*U.derivative:=by
  rw[eu,derivative_mul,uc9,zero_mul,zero_add,mul_left_comm a] at dj
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp dj
 rw[eu,udK.u4F,k,zero_mul,add_zero,udK.u4F,
  uc9,k2,zero_mul,zero_mul,add_zero,add_zero,derivative_mul,uc9,
  zero_mul,zero_add,mul_add]
 apply dvd_add
 ·apply dvd_add
  ·convert dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (τ^2)) mn) (a*L κ U) using 1
   ring
  convert dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl (τ^2)) u) M.derivative using 1
  ring
 convert mul_dvd_mul f mn using 1
 ring
theorem uDjA {a b c τ M H h κ Z₀:K[X]} (tn:τ≠0) (td:τ.derivative=0)
  (hm:h∣M) (ht:h∣τ) (mh:hasseDeriv 2 M=κ*M.derivative) (cp:IsCoprime τ H)
  (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative) (pc:τ∣(H*c).derivative)
  (zm:τ^2∣a*Z₀) (zd:Z₀.derivative=0):
  τ^2*h∣op a κ (M*(b*Z₀+c*base a b c)):=by
 have v:=zUu cp pa pb pc
 have e:(base a b c).derivative=0:=by
  simp only[base,map_add,uc9,derivative_mul (f:=(a*b).derivative),
   ukK,mul_zero,zero_mul,add_zero]
 refine xLH tn td mh hm cp pa ?_ ?_
 ·rw[mul_add,mul_left_comm a b]
  exact dvd_add (dvd_mul_of_dvd_right zm _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right v _) _)
 rw[mul_add a,<-mul_assoc a b,<-mul_assoc a c,map_add,derivative_mul,zd,mul_zero,add_zero,
  derivative_mul (f:=a*c),e,mul_zero,add_zero,mul_add]
 apply dvd_add
 ·rw[mul_left_comm a,mul_comm (a*b).derivative]
  exact mul_dvd_mul zm (ht.trans (zgE cp pa pb))
 rw[mul_left_comm a,mul_comm (a*c).derivative]
 exact mul_dvd_mul (dvd_mul_of_dvd_right v _) (ht.trans (zgE cp pa pc))
end
section
theorem uAmv (s:ubh D) (y:K[X]) (i j:Fin 3):
  (D.gj i*D.gj j).derivative*(s.R+delta s*y)=delta s*(D.gj i*(Mi D j+(D.gj j).derivative*y)+
   D.gj j*(Mi D i+(D.gj i).derivative*y)):=by
 rw[mul_add,jet s i j,derivative_mul];ring
theorem uBPN (s:ubh D):
  base (D.gj 2) (D.gj 1) (D.gj 0)*s.R^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2):=by
 unfold base mix
 rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
  jet s 2 0,jet s 2 1,jet s 1 0]
 ring
theorem uDjC (s:ubh D) (y:K[X]):
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
    (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y)=
  mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)+
    y^2*base (D.gj 2) (D.gj 1) (D.gj 0):=by
 have e:base (D.gj 2) (D.gj 1) (D.gj 0)*(s.R+delta s*y)^2=(delta s)^2*
   mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
    (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y):=by
  unfold base mix
  rw[add_mul,<-mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
   uAmv s y 2 0,uAmv s y 2 1,uAmv s y 1 0]
  ring
 apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
 rw[<-e,add_pow_char _ _ 2,mul_add,mul_add,<-uBPN s]
 ring
theorem uDjD (s:ubh D) (y g v A B F l m n:K[X])
  (tn:t≠0) (gn:g≠0) (tv:t=g*v)
  (pa:D.gj 2=t^4*(g*A)) (pb:D.gj 1=t^2*(g*B)) (pc:D.gj 0=g*F)
  (pl:Mi D 0=l) (pm:Mi D 1=t*(g*m)) (pn:Mi D 2=t^3*(g*n)):
  let Z₀:=mix A B F (v*l) m n
  Z₀.derivative=0/\
  mix A B F (v*(l+(g*F).derivative*y)) (m+v*(g*B).derivative*y) (n+v*(g*A).derivative*y)
   =Z₀+(t*y)^2*base A B F:=by
 dsimp only
 have d:=uDjC s y
 have w:(mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)).derivative=0:=by
  have e:=congrArg derivative (uBPN s)
  have db:(base (D.gj 2) (D.gj 1) (D.gj 0)).derivative=0:=by
   simp only[base,map_add,uc9,derivative_mul (f:=(D.gj 2*D.gj 1).derivative),
    ukK,mul_zero,zero_mul,add_zero]
  rw[derivative_mul,uc9,db,zero_mul,mul_zero,zero_add,
   derivative_mul,uc9,zero_mul,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (uiH s))
 have ea:t^3*(g*n)+(t^4*(g*A)).derivative*y=t^3*(g*(n+v*(g*A).derivative*y)):=by
  rw[derivative_mul,ufG,zero_mul,zero_add,tv];ring
 have eb:t*(g*m)+(t^2*(g*B)).derivative*y=t*(g*(m+v*(g*B).derivative*y)):=by
  rw[derivative_mul,uc9,zero_mul,zero_add,tv];ring
 rw[pa,pb,pc,pl,pm,pn,ea,eb,ztc,ztc,zwh,
  show t*(l+(g*F).derivative*y)=g*v*(l+(g*F).derivative*y) by rw[tv],
  u7n,show t*l=g*v*l by rw[tv],u7n] at d
 rw[pa,pb,pc,pl,pm,pn,ztc,show t*l=g*v*l by rw[tv],u7n] at w
 constructor
 ·have dw:=w
  simp only[derivative_mul,uc9,show (t^6).derivative=0 by
   rw[show 6=3*2 from rfl,pow_mul,uc9],mul_zero,zero_mul,zero_add] at dw
  exact (mul_eq_zero.mp ((mul_eq_zero.mp dw).resolve_left (mul_ne_zero (pow_ne_zero 6 tn)
   (pow_ne_zero 2 gn)))).resolve_left (pow_ne_zero 2 gn)
 apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 tn) (pow_ne_zero 2 gn)) (pow_ne_zero 2 gn))
 linear_combination d
end
section
theorem zCd {v h U:K[X]} (vn:v≠0) (vd:v.derivative=0) (hd:h.derivative=1)
  (u:v*h∣U) (ud:v*h∣U.derivative):v*h^2∣U:=by
 obtain ⟨D₀,e⟩:=u
 rw[e,mul_assoc,derivative_mul,vd,zero_mul,zero_add,derivative_mul,hd,one_mul] at ud
 have d:=(mul_dvd_mul_iff_left vn).mp ud
 obtain ⟨J,ej⟩:=(dvd_add_left (dvd_mul_right h D₀.derivative)).mp d
 exact ⟨J,by rw[e,ej];ring⟩
theorem zIx {F A t g v H h:K[X]} (gn:g≠0) (vn:v≠0)
  (tv:t=g*v) (cp:IsCoprime v (H*F))
  (hf:t^2*h∣(t*H*(g*F)).derivative) (ha:t^2*h∣(t*H*(g*A)).derivative)
  (hd:h.derivative=1):
  v.derivative=0/\v*h^2∣(H*A).derivative:=by
 have cut (P:K[X]) (k:t^2*h∣(t*H*(g*P)).derivative):v^2*h∣(v*(H*P)).derivative:=by
  rw[show t*H*(g*P)=g^2*(v*(H*P)) by rw[tv];ring,derivative_mul,uc9,
   zero_mul,zero_add,tv,mul_pow,mul_assoc] at k
  exact (mul_dvd_mul_iff_left (pow_ne_zero 2 gn)).mp k
 have fv:=(cut F hf)
 rw[pow_two,mul_assoc,derivative_mul] at fv
 have q:v∣v.derivative:=cp.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_right v _)).mp ((dvd_mul_right v _).trans fv))
 have vd:v.derivative=0:=by
  by_cases z:v.natDegree=0
  ·exact derivative_of_natDegree_zero z
  by_contra n
  exact (Nat.not_le_of_lt (natDegree_derivative_lt z)) (natDegree_le_of_dvd q n)
 have f:=cut A ha
 rw[pow_two,mul_assoc,derivative_mul,vd,zero_mul,zero_add] at f
 refine ⟨vd,zCd vn vd hd ((mul_dvd_mul_iff_left vn).mp f) ?_⟩
 rw[ukK]
 exact dvd_zero _
theorem zBI {v H L₀ h m F:K[X]} (vn:v≠0) (vd:v.derivative=0) (hd:h.derivative=1)
  (cp:IsCoprime (v*h^2) H) (ld:L₀.derivative=0) (md:m.derivative=0)
  (fc:v*h^2∣(H*F).derivative)
  (pm:v*h∣H*m+L₀*F):v*h^2∣H*m+L₀*F:=by
 apply cp.dvd_of_dvd_mul_left
 rw[show H*(H*m+L₀*F)=H^2*m+L₀*(H*F) by ring]
 apply zCd vn vd hd
 ·convert dvd_mul_of_dvd_right pm H using 1
  ring
 rw[map_add,derivative_mul,uc9,md,mul_zero,zero_mul,zero_add,zero_add,
  derivative_mul (f:=L₀),ld,zero_mul,zero_add]
 apply dvd_mul_of_dvd_right
 exact (mul_dvd_mul (dvd_refl v) (dvd_pow_self _ (by decide:2≠0))).trans fc
theorem qoi {t g v y A m:K[X]} (tn:t≠0) (gn:g≠0) (tv:t=g*v)
  (vd:v.derivative=0) (yd:y.derivative=0) (md:(t*(g*m)).derivative=0):
  (m+v*(g*A).derivative*y).derivative=0:=by
 have e:(t*g).derivative=0:=by
  rw[show t*g=g^2*v by rw[tv];ring,derivative_mul,uc9,vd,zero_mul,mul_zero,zero_add]
 rw[<-mul_assoc,derivative_mul,e,zero_mul,zero_add] at md
 have m0:=(mul_eq_zero.mp md).resolve_left (mul_ne_zero tn gn)
 simp only[map_add,m0,derivative_mul (f:=v*(g*A).derivative),derivative_mul (f:=v),vd,
  ukK,yd,mul_zero,zero_mul,add_zero]
theorem uDi9 {t g v F c:K[X]} (gn:g≠0) (tv:t=g*v) (gc:c=g*F)
  (ge:g=EuclideanDomain.gcd t c):IsCoprime v F:=by
 refine ⟨EuclideanDomain.gcdA t c,EuclideanDomain.gcdB t c,?_⟩
 apply mul_left_cancel₀ gn
 rw[mul_one]
 calc
  _=t*EuclideanDomain.gcdA t c+c*EuclideanDomain.gcdB t c:=by
   linear_combination -(EuclideanDomain.gcdA t c)*tv-(EuclideanDomain.gcdB t c)*gc
  _=g:=by rw[<-EuclideanDomain.gcd_eq_gcd_ab,<-ge]
end
section
theorem uA89 {A B F H L m n:K[X]} (l:K[X]) (cp:IsCoprime t H)
  (pm:t∣H*m+L*F) (pn:t∣H*n+L*B) (pz:t∣L*A):
  t∣mix A B F (t*l) m n:=by
 obtain ⟨U,pu⟩:=pm
 obtain ⟨V,pv⟩:=pn
 obtain ⟨Z₀,hz⟩:=pz
 have pm:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
 have pn:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
 have num:H^2*mix A B F (t*l) m n=mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
 have cy:IsCoprime t (H^2):=cp.pow_right
 apply cy.dvd_of_dvd_mul_left
 rw[num,pm,pn,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
  t*(A*U+B*V+Z₀*F)+L*B^2 by linear_combination F*hz,
  show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
 refine ⟨t*((A*H*l+F*V)^2+(A*U+B*V+Z₀*F)*(B*H*l+F*U))+
  L*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U)),?_⟩
 linear_combination F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])
theorem qO8 (s:ubh D) (h g v A B F l m n H L₀ y:K[X])
  (tn:t≠0) (gn:g≠0) (tv:t=g*v)
  (hd:h.derivative=1) (hm:h∣Ndom) (hg:h∣g)
  (ea:D.gj 2=t^4*(g*A)) (eb:D.gj 1=t^2*(g*B)) (ec:D.gj 0=g*F)
  (el:Mi D 0=l) (em:Mi D 1=t*(g*m)) (en:Mi D 2=t^3*(g*n))
  (cp:IsCoprime t H) (cf:IsCoprime v F)
  (ld:L₀.derivative=0) (yd:y.derivative=0)
  (pa:t^2*h∣(t*H*(g*A)).derivative) (pb:t^2*h∣(t*H*(g*B)).derivative)
  (pc:t^2*h∣(t*H*(g*F)).derivative)
  (pl:h∣l+(g*F).derivative*y)
  (pm:v*h∣H*(m+v*(g*B).derivative*y)+L₀*F)
  (pn:v*h∣H*(n+v*(g*A).derivative*y)+L₀*B)
  (pz:v*h∣L₀*A):
  (∀f:Twin s,(v*h^2)^2*h∣op A f.κ (Ndom*(B*mix A B F (v*l) m n+F*base A B F)))/\
  (v*h^2)^3∣A*(mix A B F (v*l) m n)^2+B*mix A B F (v*l) m n*base A B F+F*(base A B F)^2:=by
 have vn:v≠0:=right_ne_zero_of_mul (tv ▸ tn:g*v≠0)
 have vt:v∣t:=by rw[tv];exact dvd_mul_left _ _
 have gt:g∣t:=by rw[tv];exact dvd_mul_right _ _
 have cv:=(cp.of_isCoprime_of_dvd_left vt)
 have ch:=(cp.of_isCoprime_of_dvd_left (hg.trans gt))
 have ct:IsCoprime (v*h^2) H:=cv.mul_left ch.pow_left
 have pv:=cv.mul_right cf
 obtain ⟨vd,ac⟩:=zIx gn vn tv pv pc pa hd
 have bc:=(zIx gn vn tv pv pc pb hd).2
 have cc:=(zIx gn vn tv pv pc pc hd).2
 have md:(m+v*(g*B).derivative*y).derivative=0:=by
  apply qoi tn gn tv vd yd
  rw[<-em];exact uif _
 have nd:(n+v*(g*A).derivative*y).derivative=0:=by
  apply qoi tn gn tv vd yd
  have d:(t^2*(t*(g*n))).derivative=0:=by
   rw[<-mul_assoc,<-pow_succ,<-en]
   exact uif _
  rw[derivative_mul,uc9,zero_mul,zero_add] at d
  exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 tn)
 have mc:=zBI vn vd hd ct ld md cc pm
 have nc:=zBI vn vd hd ct ld nd bc pn
 have zc:=zBI (m:=0) vn vd hd ct ld derivative_zero ac
   (by rw[mul_zero,zero_add];exact pz)
 rw[mul_zero,zero_add] at zc
 have lc:h^2∣l+(g*F).derivative*y:=by
  have d:(l+(g*F).derivative*y).derivative=0:=by
   rw[<-el,map_add,derivative_mul,ukK,yd,mul_zero,zero_mul,zero_add,add_zero]
   exact uif _
  have e:=zCd one_ne_zero derivative_one hd (by rw[one_mul];exact pl:1*h∣l+(g*F).derivative*y)
   (by rw[d];exact dvd_zero _)
  rwa [one_mul] at e
 have tn':v*h^2≠0:=mul_ne_zero vn (pow_ne_zero 2 (ne_zero_of_dvd_ne_zero gn hg))
 have td:(v*h^2).derivative=0:=by rw[derivative_mul,vd,uc9,zero_mul,mul_zero,zero_add]
 obtain ⟨zd,zm⟩:=uDjD s y g v A B F l m n tn gn tv ea eb ec el em en
 have db:=zUu ct ac bc cc
 obtain ⟨o,eo⟩:=lc
 have dc:=uAhc o ct mc nc zc
 rw[eo,<-mul_assoc v] at zm
 rw[zm,mul_add] at dc
 have dm:(v*h^2)^2∣A*mix A B F (v*l) m n:=
  (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)).mp dc
 refine ⟨fun f=>uDjA tn' td hm (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) v)
  f.mh ct ac bc cc dm zd,?_⟩
 have dw:=uA89 o ct mc nc zc
 rw[zm] at dw
 let M:=mix A B F (v*l) m n
 let Q:=base A B F
 have d:v*h^2∣M:=(dvd_add_left (dvd_mul_of_dvd_right
  ((dvd_pow_self _ (by decide:2≠0)).trans db) _)).mp dw
 rw[pow_succ _ 2,pow_two M,<-mul_assoc A]
 exact dvd_add (dvd_add (mul_dvd_mul dm d)
  (by rw[mul_comm (B*M)];exact mul_dvd_mul db (dvd_mul_of_dvd_right d _)))
   (by rw[pow_two Q];exact dvd_mul_of_dvd_right (mul_dvd_mul db
    ((dvd_pow_self _ (by decide:2≠0)).trans db)) _)
end
end
end uhr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end
section
section UnitBlockDarbouxMirror51
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
section
structure upG (x:L) (B:ℕ) (u:K[X]):Prop where
 un:u≠0
 unit:(u.map ι).eval x=1
 eig:u.derivative=0
 jet:(X-C x)^(8*B+100)∣u.map ι-1
theorem uDzM (x:L) (B:ℕ) (V:Finset K) (Q:K-> K[X])
  (qn:∀y∈V,((Q y).map ι).eval x≠0):
  ∃u:K[X],upG x B u/\∀y∈V,Q y∣u:=by
 let w:=∏ y∈V,Q y
 let m:=minpoly K x
 have n:(w.map ι).eval x≠0:=by
  change evalRingHom x (mapRingHom ι (∏ y∈V,Q y))≠0
  rw[map_prod,map_prod]
  exact Finset.prod_ne_zero_iff.mpr qn
 have z:(m.map ι).eval x=0:=by
  rw[eval_map]
  exact minpoly.aeval K x
 have cp:IsCoprime m w:=by
  apply (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=K) x)).coprime_iff_not_dvd.mpr
  rintro ⟨r,h⟩
  exact n (by rw[h,Polynomial.map_mul,eval_mul,z,zero_mul])
 obtain ⟨r,s,e⟩:=cp.pow_left (m:=8*B+100)
 have dn:(X-C x)^(8*B+100)∣((s*w)^2).map ι-1:=by
  have d:(m.map ι)^(8*B+100)∣((s*w)^2).map ι-1:=by
   have m0:m^(8*B+100)∣(s*w)^2-1:=⟨-r*(s*w+1),by linear_combination (s*w+1)*e⟩
   simpa only [coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one] using
    map_dvd (mapRingHom ι) m0
  exact dvd_trans (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr z) _) d
 have we:(((s*w)^2).map ι).eval x=1:=by
  apply sub_eq_zero.mp
  suffices p:IsRoot (((s*w)^2).map ι-1) x by simpa [IsRoot] using p
  exact dvd_iff_isRoot.mp (dvd_trans (dvd_pow_self _ (by omega)) dn)
 refine ⟨(s*w)^2,⟨?_,we,?_,dn⟩,?_⟩
 ·intro l
  simp[l] at we
 ·rw[sq,derivative_mul,mul_comm (s*w),CharTwo.add_self_eq_zero]
 ·intro j h
  exact dvd_pow (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q h) s) (by decide)
namespace upG
variable {x:L} {B:ℕ} {u:K[X]} (a:upG x B u)
include a
theorem scale (D:ubN):
  resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*uho D:=by
 have m:=S47.scaled D u 0
 rw[taylor_zero,taylor_zero] at m
 unfold F47 H47 ujl
 rw[resultant_map_map,m]
 unfold uho f h
 rw[resultant_map_map,map_mul,map_pow]
 rfl
theorem upper (D:ubN):
  (F47 D u).natDegree<=5/\(H47 D u).natDegree=4:=by
 constructor
 ·apply natDegree_map_le.trans
  unfold S47.sc
  apply (natDegree_C_mul_le _ _).trans
  rw[natDegree_scaleRoots]
  exact D.uj0
 ·unfold H47 ujl
  rw[S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
   natDegree_scaleRoots,D.uhq]
theorem res (ct:ChartNative47 D):
  resultant (F47 D u) (H47 D u) 5 4≠0/\
  rootMultiplicity x (resultant (F47 D u) (H47 D u) 5 4)=
   rootMultiplicity x (uho D):=by
 rw[a.scale]
 have n:(u.map ι)^20≠0:=pow_ne_zero _ (by intro e;have j:=a.unit;simp[e] at j)
 have w:=mul_ne_zero n (show uho D≠0 from ct.rn)
 have t:¬IsRoot ((u.map ι)^20) x:=by simp[IsRoot,eval_pow,a.unit]
 rw[rootMultiplicity_mul w,rootMultiplicity_eq_zero t,zero_add]
 exact ⟨w,rfl⟩
end upG
namespace upG
variable {x:L} {B:ℕ} {u:K[X]} (a:upG x B u)
include a
theorem sect {Q P b:K[X]} (e:u=Q*b) (g:liftC D P Q=0/\weI D P Q≠0):
  let zz:=(b*P).map ι
  (F47 D u).eval zz=(H47 D u).eval zz*zz.derivative/\
  (H47 D u).eval zz≠0/\
  rootMultiplicity x ((H47 D u).eval zz)=rootMultiplicity x ((weI D P Q).map ι):=by
 have c:liftC D (b*P) u=0:=by rw[e,mul_comm Q,Vx7,g.1,mul_zero]
 have h:weI D (b*P) u=b^4*weI D P Q:=by rw[e];unfold weI;ring
 have v:wnC D (b*P) u=weI D (b*P) u*(b*P).derivative:=by
  rw[liftC,a.eig,mul_zero,add_zero] at c
  apply mul_left_cancel₀ a.un
  rw[show u*(weI D (b*P) u*(b*P).derivative)=(b*P).derivative*u*weI D (b*P) u by ring]
  rw[eq_neg_of_add_eq_zero_left c,CharTwo.neg_eq]
 have ev:(b.map ι).eval x≠0:=by
  intro z
  have:=a.unit
  rw[e,Polynomial.map_mul,eval_mul,z,mul_zero] at this
  exact zero_ne_one this
 have bn:b.map ι≠0:=by intro z;simp[z] at ev
 have gn:(weI D P Q).map ι≠0:=by
  intro z
  exact g.2 ((Polynomial.map_injective ι ι.injective) (by rwa [Polynomial.map_zero]))
 have t:=mul_ne_zero (pow_ne_zero 4 bn) gn
 have z:¬IsRoot ((b.map ι)^4) x:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ ev
 dsimp only[F47,H47,ujl]
 have se (p:BiPoly K):(p.map (mapRingHom ι)).eval ((b*P).map ι)=(p.eval (b*P)).map ι:=
  eval_map_apply (f:=mapRingHom ι) (x:=b*P) (p:=p)
 rw[se,se,S47.fval _ a.un,S47.hval _ a.un,v,h,derivative_map,Polynomial.map_mul,Polynomial.map_mul,
  Polynomial.map_pow,rootMultiplicity_mul t,rootMultiplicity_eq_zero z,zero_add]
 exact ⟨rfl,t,rfl⟩
end upG
end
section
theorem uAkV {a b:L[X]} (w:a∣b-1) (k:ℕ):a∣b^k-1:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,show b^k*b-1=(b^k-1)*b+(b-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ih _) w
namespace upG
variable {x:L} {B:ℕ} {u:K[X]} (e:upG x B u)
include e
theorem close {p:BiPoly K} {d:ℕ} (k:p.natDegree<= d) (c:L):
  Jet49.bcut (shiftBi x c (ujl p u d)-shiftBi x c (p.map (mapRingHom ι))) (8*B+100):=by
 let m:=(X-C x)^(8*B+100)
 have v:C m∣ujl p u d-p.map (mapRingHom ι):=by
  refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro j
  rw[ujl,coeff_sub,coeff_map,coeff_map,uoC _ k,map_mul,_root_.map_pow,
   show ∀ a b:L[X],a*b-a=a*(b-1) by intros;ring]
  exact dvd_mul_of_dvd_right (uAkV e.jet _) _
 obtain ⟨r,h⟩:=v
 have t:shiftBi x c (C m)=C (X:L[X])^(8*B+100):=by
  rw[shiftBi_C]
  simp[m,sub_comp,pow_comp]
 unfold Jet49.bcut
 refine ⟨shiftBi x c r,?_⟩
 rw[<-t,<-ukZ,<-h]
 unfold shiftBi
 rw[Polynomial.map_sub,sub_comp]
end upG
theorem zDg {B:ℕ} {p q:BiPoly L} (e:Jet49.bcut (p-q) (8*B+100)):wpi p q:=by
 unfold wpi
 rw[map_pow]
 exact dvd_trans (pow_dvd_pow _ (show 8<=8*B+100 by omega)) e
theorem upG.parity {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) (D:ubN) (c:L):
  zwG (shiftBi x c (F47 D u)) (shiftBi x c (H47 D u)):=by
 have pow (n:ℕ):derivative (u^n)=0:=by simp[derivative_pow,e.eig]
 have v:dXBi (F47 D u)=0/\(H47 D u).derivative=0/\(F47 D u).derivative=dXBi (H47 D u):=by
  apply uAmq
  ·intro j
   rw[F47,ujl,coeff_map,uoC _ D.uj0,coe_mapRingHom,
    derivative_map,derivative_mul,(uwX D j).2.1,pow]
   simp
  ·intro j
   rw[F47,H47,ujl,ujl,coeff_map,coeff_map,uoC _ D.uj0,
    uoC _ D.uhq.le,coe_mapRingHom,derivative_map,
    derivative_mul,(uwX D j).1,pow,mul_zero,add_zero,show 5-(2*j+1)=4-2*j by omega]
  ·intro j
   rw[H47,ujl,coeff_map,uoC _ D.uhq.le,(uwX D j).2.2,zero_mul,map_zero]
 have z:shiftBi x c 0=0:=by simp[shiftBi]
 apply uAjB
 ·rw[(uht.wzH _ _ _).1,v.1,z]
 ·rw[(uht.wzH _ _ _).2,v.2.1,z]
 ·rw[(uht.wzH _ _ _).2,(uht.wzH _ _ _).1,v.2.2]
theorem upG.chart {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) (ct:ChartNative47 D) (y:L):
  Jet49.Shift (F47 D u) (H47 D u) x y:=by
 have p:=e.parity D y
 have k:=e.upper D
 refine ⟨k.1,k.2,(e.res ct).1,?_,p.hodd,p.fe⟩
 rw[(zDg (e.close D.uj0 0)).res,(zDg (e.close D.uhq.le 0)).res]
 exact ct.prim x
end
section
open Jet49
section
theorem uAjI (P:K[X]) (x:L) (σ:L≃ₐ[K]L):
  rootMultiplicity (σ x) (P.map ι)=rootMultiplicity x (P.map ι):=by
  let f:=σ.toRingEquiv.toRingHom
  have h:f.comp ι=ι:=RingHom.ext fun z=>σ.commutes z
  have e:=eq_rootMultiplicity_map (p:=P.map ι) (f:=f) σ.injective x
  rw[Polynomial.map_map,h] at e
  exact e.symm
def qCj (B:ℕ) (x:L) (P:K[X]):ℕ:=if P=0 then B else rootMultiplicity x (P.map ι)
def jq0 (D:ubN) (P Q:K[X]) (k:ℕ):=Q^2*D.f0.coeff k+(Q*D.f1.coeff k*P).derivative
def zko (D:ubN) (P Q:K[X]) (B:ℕ) (x:L) (j:ℕ):ℕ:=if j=0 then 0 else
  min (rootMultiplicity x ((weI D P Q).map ι))
  (min (qCj B x (D.f1.coeff 4)+4*j) (min (qCj B x (D.f1.coeff 2)+2*j)
   (min (qCj B x (jq0 D P Q 4)+3*j+1) (qCj B x (jq0 D P Q 2)+j+1))))
theorem uCWx (D:ubN) (P Q:K[X]) (B:ℕ) (x:L) (j:ℕ) (σ:L≃ₐ[K]L):
  zko D P Q B (σ x) j=zko D P Q B x j:=by
  simp only[zko,qCj,uAjI]
theorem uApi {x:L} (B:ℕ) (A:K[X]):
  ordB B (taylor x (A.map ι))=qCj B x A:=by
  by_cases n:A=0
  ·simp[ordB,qCj,n]
  have m:A.map ι ≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr n
  have r:taylor x (A.map ι)≠0:=fun v=>m ((taylorEquiv x).injective (by simpa using v))
  rw[ordB,if_neg r,qCj,if_neg n]
  exact u3Y.u2b m x
theorem uAZt (B:ℕ) (x:L) (A U:K[X]) (un:(U.map ι).eval x≠0):
  qCj B x (A*U)=qCj B x A:=by
  by_cases n:A=0
  ·simp[n]
  have u:U.map ι≠0:=by intro z;simp[z] at un
  have n':U≠0:=by intro z;simp[z] at u
  have k:¬ IsRoot (U.map ι) x:=un
  rw[qCj,if_neg (mul_ne_zero n n'),qCj,if_neg n,Polynomial.map_mul,
   rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr n) u),
   rootMultiplicity_eq_zero k,add_zero]
theorem upG.ax {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) (j:ℕ) (l:j<=4):
  ordB B (taylor x ((H47 D u).coeff j))=qCj B x (D.f1.coeff j):=by
  rw[H47,ujl,coeff_map,uoC _ D.uhq.le,coe_mapRingHom,uApi,
   uAZt _ _ _ _ (by rw[Polynomial.map_pow,eval_pow,e.unit,one_pow];exact one_ne_zero)]
theorem uBk6 {Q u b:K[X]} (h:u=Q*b) (ep:u.derivative=0)
  (P A V:K[X]) (k:ℕ):
  (V*u^(k+1)+(A*u^k*(b*P)).derivative)*Q^2 =
   (Q^2*V+(Q*A*P).derivative)*u^(k+1):=by
  have e:(u^k).derivative=0:=by simp[derivative_pow,ep]
  have d:Q.derivative*b+Q*b.derivative=0:=by rwa [h,derivative_mul] at ep
  rw[pow_succ,derivative_mul,derivative_mul,e,
   derivative_mul,derivative_mul,derivative_mul,show u^k*u=u^k*(Q*b) by rw[<-h]]
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination u^k*Q*A*P*d-u^k*Q*b*A*P*Q.derivative*two
theorem upG.ax' {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) (j:ℕ) (l:j<=4)
  {P Q b:K[X]} (z:u=Q*b) (qn:(Q.map ι).eval x≠0):
  ordB B (taylor x ((F47 D u).coeff j)+(taylor x ((H47 D u).coeff j)*
    taylor x ((b*P).map ι)).derivative)=qCj B x (jq0 D P Q j):=by
  rw[<-taylor_mul,<-taylor_derivative,<-map_add,F47,H47,ujl,ujl,coeff_map,coeff_map,
   uoC _ D.uj0,uoC _ D.uhq.le,coe_mapRingHom,
   <-Polynomial.map_mul,derivative_map,<-Polynomial.map_add,uApi,
   show 5-j=4-j+1 by omega]
  rw[<-uAZt B x _ (Q^2) (by rwa [Polynomial.map_pow,eval_pow,pow_ne_zero_iff (by decide)]),
   uBk6 z e.eig,uAZt _ _ _ _ (by rw[Polynomial.map_pow,eval_pow,e.unit,one_pow];exact one_ne_zero)]
  rfl
end
section
theorem uBPs {g p:BiPoly L} {x y:L} (e:g=shiftBi x y p) (j:ℕ):
  (g.comp (X+C (C y))).coeff j=taylor x (p.coeff j):=by
  rw[e,shiftBi,comp_assoc,add_comp,C_comp,X_comp,<-add_assoc,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
  simp[taylor_apply,add_comm]
theorem VmF (g:Curve L) (y:L):
  (g.h.comp (X+C (C y))).coeff 4=g.a/\
  (g.h.comp (X+C (C y))).coeff 2=g.b/\
  (g.f.comp (X+C (C y))).coeff 4=g.u+g.a.derivative*C y/\
  (g.f.comp (X+C (C y))).coeff 2=g.v+g.b.derivative*C y:=by
  let c:BiPoly L:=C (C y)
  have sq0:(X+c)^2=X^2+c^2:=CharTwo.add_sq X c
  have q4:(X+c)^4=X^4+c^4:=add_pow_char_pow X c 2 2
  have q3:(X+c)^3=X^3+c*X^2+c^2*X+c^3:=by rw[show 3=2+1 by decide,pow_succ,sq0];ring
  have q5:(X+c)^5=X^5+c*X^4+c^4*X+c^5:=by rw[show 5=4+1 by decide,pow_succ,q4];ring
  simp only[Curve.h,Curve.f,add_comp,mul_comp,pow_comp,C_comp,X_comp]
  change (((C g.a*(X+c)^4+C g.b*(X+c)^2+C g.c).coeff 4=g.a)/\_)
  dsimp[c] at sq0 q4 q3 q5 ⊢
  simp only[sq0,q4,q3,q5,coeff_add,coeff_C_mul,coeff_X_pow,<-C_pow,coeff_C,coeff_X]
  norm_num
  exact ⟨add_comm _ _,add_comm _ _⟩
end
section
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
theorem uBF2 (p:BiPoly L) (x y:L):
  shiftBi x y p=(p.map (shifted x)).comp (C (C y)+X):=by
  have e:compRingHom (C x+X)=shifted x:=by
   ext z<;>simp[shifted,taylor_apply,add_comm]
  rw[shiftBi,e]
theorem upG.high {x:L} {B:ℕ} {u:K[X]} (e:upG x B u) {P Q b:K[X]}
  (eq:u=Q*b) (qn:(Q.map ι).eval x≠0):
  high (8*B+100) (move x (liftRat K L (φ P/φ Q))-ψ (taylor x ((b*P).map ι))):=by
  let T:=taylor x (Q.map ι)
  have nz:T.eval 0≠0:=by rwa [show T=_ from rfl,taylor_eval,zero_add]
  have tn:ψ T≠0:=fun v=>nz (by rw[(IsFractionRing.injective L[X] _)
   (show ψ T=ψ 0 from v.trans (map_zero _).symm),eval_zero])
  have v:(X:L[X])^(8*B+100)∣taylor x (P.map ι)-T*taylor x ((b*P).map ι):=by
   have c:(X-C x)^(8*B+100)∣P.map ι -Q.map ι*((b*P).map ι):=by
     have p:P.map ι -Q.map ι*((b*P).map ι)= -(u.map ι-1)*P.map ι:=by
      rw[eq,Polynomial.map_mul,Polynomial.map_mul];ring
     exact p ▸ dvd_mul_of_dvd_left (dvd_neg.mpr e.jet) _
   simpa only [T,taylor_mul,map_sub] using (uqU x _ _).mpr c
  obtain ⟨r,v⟩:=v
  refine ⟨r,T,nz,?_⟩
  rw[map_div₀,unS,unS,map_div₀,move_map,move_map,<-v,map_sub,map_mul,mul_sub]
  exact congrArg (· - ψ T*ψ (taylor x ((b*P).map ι))) (mul_div_cancel₀ _ tn)
end
section
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
theorem upG.mass {x y:L} {B:ℕ} {u:K[X]} (e:upG x B u)
  {P Q b:K[X]} (z:u=Q*b) (qn:(Q.map ι).eval x≠0)
  (g:Curve L) (gf:g.f=shiftBi x y (F47 D u)) (gh:g.h=shiftBi x y (H47 D u))
  (s:g.Sect B) (sp:s.P=taylor x ((b*P).map ι)-C y)
  (sr:s.r=rootMultiplicity x ((weI D P Q).map ι)) (j:ℕ):
  s.M j=zko D P Q B x j:=by
  obtain ⟨a,c,w,v⟩:=VmF g y
  rw[uBPs gh] at a c
  rw[uBPs gf] at w v
  have e4:=e.ax' (D:=D) (P:=P) 4 (by decide) z qn
  have e2:=e.ax' (D:=D) (P:=P) 2 (by decide) z qn
  have lc (r:L[X]):(r*C y).derivative=r.derivative*C y:=by rw[derivative_mul,derivative_C,mul_zero,add_zero]
  have v4:g.E s.P=taylor x ((F47 D u).coeff 4)+(taylor x ((H47 D u).coeff 4)*taylor x ((b*P).map ι)).derivative:=by
   rw[Curve.E,sp,w,a,mul_sub,derivative_sub,lc,
    sub_eq_add_neg,CharTwo.neg_eq,add_assoc,add_comm _ (g.a.derivative*C y)]
  have v2:g.D s.P=taylor x ((F47 D u).coeff 2)+(taylor x ((H47 D u).coeff 2)*taylor x ((b*P).map ι)).derivative:=by
   rw[Curve.D,sp,v,c,mul_sub,derivative_sub,lc,
    sub_eq_add_neg,CharTwo.neg_eq,add_assoc,add_comm _ (g.b.derivative*C y)]
  rw[Curve.Sect.M,zko,sr,Curve.Sect.e,Curve.Sect.d,v4,v2,e4,e2,
   Curve.Sect.a,Curve.Sect.b,<-a,<-c,e.ax (D:=D) 4 (by decide),e.ax (D:=D) 2 (by decide)]
theorem uArd (ct:ChartNative47 D) (x y:L) (V:Finset K) (P Q:K-> K[X]) (B:ℕ)
  (qn:∀t∈V,((Q t).map ι).eval x≠0)
  (c:∀t∈V,liftC D (P t) (Q t)=0/\weI D (P t) (Q t)≠0)
  (cap:∀t∈V,rootMultiplicity x ((weI D (P t) (Q t)).map ι)<= B):
  ∃g:Curve L,g.a≠0/\g.Prim/\resultant g.f g.h 5 4≠0/\
   rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity x (uho D)/\
   bcut (g.f-shiftBi x y (f D)) (8*B+100)/\bcut (g.h-shiftBi x y (h D)) (8*B+100)/\
   ∀t∈V,∃s:g.Sect B,
    s.r=rootMultiplicity x ((weI D (P t) (Q t)).map ι)/\
    high (8*B+100) (move x (liftRat K L (φ (P t)/φ (Q t)))-ψ (C y+s.P))/\
    (s.P.eval 0=0↔((P t).map ι).eval x=y*((Q t).map ι).eval x)/\
    (∀j:ℕ,s.M j=zko D (P t) (Q t) B x j):=by
  obtain ⟨u,e,d⟩:=uDzM x B V Q qn
  obtain ⟨g,gf,gh,an,hp,rn,eq⟩:=(e.chart ct y).choose
  refine ⟨g,an,hp,rn,eq.trans (e.res ct).2,by rw[gf];exact e.close D.uj0 _,
   by rw[gh];exact e.close D.uhq.le _,?_⟩
  intro t ht
  obtain ⟨b,z⟩:=d t ht
  obtain ⟨sol,nn,r⟩:=e.sect z (c t ht)
  obtain ⟨s,sp,sr⟩:=Shift.zvU g gf gh (B:=B) _ nn sol (r.le.trans (cap t ht))
  refine ⟨s,sr.trans r,?_,?_,e.mass z (qn t ht) g gf gh s sp (sr.trans r)⟩
  ·rw[sp,add_sub_cancel]
   exact e.high z (qn t ht)
  ·rw[sp,eval_sub,eval_C,taylor_eval,zero_add,sub_eq_zero,Polynomial.map_mul,eval_mul]
   rw[<-mul_right_inj' (qn t ht),<-mul_assoc,<-eval_mul,<-Polynomial.map_mul,<-z,e.unit,one_mul,mul_comm _ y]
end
section
theorem uAmt (ct:ChartNative47 D) (S:ubh D) (i:I)
  (u:S.isU0 i) (g:Curve L) (gf:wpi g.f (sf D i)) (gh:wpi g.h (sh D i))
  (a:g.Core 4) (ha:g.a.eval 0 ≠0):
  ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5:=by
  have e:Shift (f D) (h D) (x i) (y D i):=⟨ct.fc,ct.hc,ct.rn,ct.prim _,ct.hodd i,ct.fe i⟩
  obtain ⟨q,qf,qh,_,_,_,_⟩:=e.choose
  have nf:wpi g.f q.f:=by rw[qf];exact gf
  have nh:wpi g.h q.h:=by rw[qh];exact gh
  have k:q.Core 4:=⟨(nf.ord (by decide:4<=8)).mp a.pf,(nh.ord (by decide:4<=8)).mp a.ph,
   by rw[<-nf.ord (by decide:4+1<=8),<-nh.ord (by decide:4+1<=8)];exact a.ex,a.top⟩
  have b:q.a.eval 0 ≠0:=by
   have m (r:Curve L):(residue r.h).coeff 4=r.a.eval 0:=by
     rw[residue,coeff_map]
     simp[Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C]
   rwa [<-m,<-nh.res,m]
  obtain ⟨z,e⟩:=Twin.Cool.Link.Root.uCZb S i u q qf qh k b
  have n:wpi (g.f+C (C z)*g.h) (q.f+C (C z)*q.h):=by
   unfold wpi
   rw[add_sub_add_comm,<-mul_sub]
   exact dvd_add nf (dvd_mul_of_dvd_right nh _)
  exact ⟨z,(n.ord (by decide:5<=8)).mpr e⟩
end
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
namespace ug1
section
def At (D:ubN) (W T:ℕ):Prop:=
 (T+W)%2=0/\
 (∀j,(h D).coeff (2*j)≠0->((h D).coeff (2*j)).natDegree+2*j*W<= T)/\
 (∀j,(f D).coeff (2*j)≠0->((f D).coeff (2*j)).natDegree+2*j*W+2<= T+W)
theorem native (D:ubN) (j:ℕ):
  (f D).coeff (2*j+1)=((h D).coeff (2*j)).derivative/\
  ((f D).coeff (2*j)).derivative=0/\(h D).coeff (2*j+1)=0:=by
  simp only[N47.h,N47.f,coeff_map,coe_mapRingHom,derivative_map,(uwX D j).1,
   (uwX D j).2.1,(uwX D j).2.2,Polynomial.map_zero,and_self]
variable {W T:ℕ}
theorem At.caps (s:At D W T):
  WeightedCap W T (h D)/\WeightedCap W (T+W-1) (f D):=by
  constructor
  ·intro j hn
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   ·rw[<-two_mul] at e
    subst j
    exact s.2.1 k hn
   ·rw[e,(native D k).2.2] at hn
    contradiction
  intro j fn
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  ·rw[<-two_mul] at e
   subst j
   have:=s.2.2 k fn
   omega
  rw[e,(native D k).1] at fn ⊢
  have n:((h D).coeff (2*k)).natDegree≠0:=fun v=>fn (derivative_of_natDegree_zero v)
  have:=natDegree_derivative_lt n
  have a:=(s.2.1 k (fun v=>n (by rw[v,natDegree_zero])))
  rw[add_mul,one_mul]
  omega
theorem At.large (s:At D W T) (ct:ChartNative47 D):4*W<= T:=by
  have hn:(h D).coeff 4≠0:=by
   rw[<-ct.hc]
   exact leadingCoeff_ne_zero.mpr (fun z=>by have:=ct.hc;rw[z,natDegree_zero] at this;omega)
  exact (Nat.le_add_left _ _).trans (s.2.1 2 hn)
theorem At.floor (s:At D W T) (ct:ChartNative47 D) (hw:1048575<= W):H D<= T:=by
  obtain ⟨a,b⟩:=s.caps
  have low:5242875<= D.W_F+1:=D.hWF_lo
  have eq:H D+1048574=D.W_F:=by unfold H;omega
  by_contra! hi
  have hsmall:WeightedCap 1048575 (D.W_F-1048575) D.f1:=by
   intro j hn
   have k:=a j (by rw[h,coeff_map,coe_mapRingHom];exact map_ne_zero hn)
   rw[h,coeff_map,coe_mapRingHom,natDegree_map] at k
   have:=Nat.mul_le_mul_left j hw
   omega
  have tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX:=by
   intro j hn
   rw[coeff_divX] at hn ⊢
   have k:=b (j+1) (by rw[f,coeff_map,coe_mapRingHom];exact map_ne_zero hn)
   rw[f,coeff_map,coe_mapRingHom,natDegree_map,add_mul,one_mul] at k
   have:=Nat.mul_le_mul_left j hw
   omega
  rcases ct.inf with t|t
  ·obtain ⟨j,jn,top⟩:=jU6 _ _ ct.fw t
   have nj:=jn
   rw[f,coeff_map,coe_mapRingHom,natDegree_map] at top
   rw[f,coeff_map,coe_mapRingHom] at nj
   cases j with
   | zero=>
    have:=uAi0 D tail hsmall
    omega
   | succ j=>
    have h:=tail j (by rw[coeff_divX];exact fun e=>nj (by rw[e,Polynomial.map_zero]))
    rw[coeff_divX] at h
    rw[Nat.succ_mul] at top
    omega
  ·obtain ⟨j,jn,top⟩:=jU6 _ _ ct.hw t
   have k:=a j jn
   have:=Nat.mul_le_mul_left j hw
   omega
theorem upper (ct:ChartNative47 D) (ix:ℕ):
  ∃ T:ℕ,At D (1048575+ix) T/\T<= H D+4*ix+2:=by
  let T:=H D+4*ix+1+(H D+4*ix+1+(1048575+ix))%2
  have q:H D+4*ix+1<= T/\T<= H D+4*ix+2:=by unfold T;omega
  refine ⟨T,⟨by unfold T;omega,?_,?_⟩,q.2⟩
  ·intro j n
   have d:=le_natDegree_of_ne_zero n
   have:=ct.hc
   have m:=Nat.mul_le_mul_right ix (show 2*j<=4 by omega)
   have:=ct.hw _ n
   rw[Nat.mul_add (2*j) 1048575 ix]
   rw[<-add_assoc]
   exact (Nat.add_le_add this m).trans ((Nat.le_succ _).trans q.1)
  intro j n
  have d:=le_natDegree_of_ne_zero n
  have:=ct.fc
  have m:=Nat.mul_le_mul_right ix (show 2*j<=4 by omega)
  have:=ct.fw _ n
  rw[Nat.mul_add (2*j) 1048575 ix]
  unfold H at *
  omega
end
section
variable {W T:ℕ}
theorem atcast (n W:ℕ) (s:(n+W)%2=0):(n:L)=(W:L):=by
  obtain ⟨j,e⟩:=Nat.even_iff.mpr s
  have u:=congrArg (fun a:ℕ=>(a:L)) e
  simp only[Nat.cast_add,CharTwo.add_self_eq_zero] at u
  exact (eq_neg_of_add_eq_zero_left u).trans (CharTwo.neg_eq _)
theorem flip (a:L[X]) (n W:ℕ) (s:(n+W)%2=0) (k:a.natDegree<= n):
  X*(reflect n a).derivative=reflect (n-1) a.derivative+C (W:L)*reflect n a:=by
  by_cases n0:n=0
  ·have k0:a.natDegree=0:=by omega
   have e:reflect n a=a:=by
    rw[n0,eq_C_of_natDegree_eq_zero k0]
    simp
   rw[<- atcast n W s,e,derivative_of_natDegree_zero k0,n0]
   simp
  rw[uAtD a n (by omega) k,atcast n W s]
  linear_combination -(reflect n a)*CharTwo.add_self_eq_zero (C (W:L))
theorem bump (a:L[X]) (n:ℕ) (k:a.natDegree<= n):
  X*reflect n a=reflect (n+1) a:=by
  have z:=reflect_mul a (1:L[X]) k (show (1:L[X]).natDegree<=1 by simp)
  rw[mul_one,reflect_one,pow_one,mul_comm (reflect n a)] at z
  exact z.symm
def top (D:ubN) (W T j:ℕ):=
  reflect (T-2*j*W) ((h D).coeff (2*j))
def bot (D:ubN) (W T j:ℕ):=
  reflect (T+W-2*j*W-2) ((f D).coeff (2*j))
def curve (D:ubN) (W T:ℕ):Curve L:=
  ⟨top D W T 2,top D W T 1,top D W T 0,bot D W T 2,bot D W T 1,bot D W T 0⟩
theorem jqJ (s:At D W T) (j:ℕ):
  X*(top D W T j).derivative=reflect (T+W-1-(2*j+1)*W) ((f D).coeff (2*j+1))+
   C (W:L)*top D W T j:=by
  rw[(native D j).1,top]
  by_cases n:(h D).coeff (2*j)=0
  ·simp[n]
  have b:=s.2.1 j n
  have e:=s.1
  rw[add_mul,one_mul,show T+W-1-(2*j*W+W)=T-2*j*W-1 by omega]
  apply flip
  ·rw[mul_assoc] at b ⊢
   omega
  omega
theorem jE9 (s:At D W T) (j:ℕ):
  X*bot D W T j=reflect (T+W-1-2*j*W) ((f D).coeff (2*j)):=by
  unfold bot
  by_cases n:(f D).coeff (2*j)=0
  ·simp[n]
  have b:=s.2.2 j n
  rw[bump _ _ (by omega),show T+W-2*j*W-2+1=T+W-1-2*j*W by omega]
end
section
theorem spare (a:L[X]) (n:ℕ) (k:a.natDegree<= n) (nz:a≠0)
  (e:(reflect n a).eval 0=0) (f:(reflect n a).derivative.eval 0=0):
  a.natDegree+2<= n:=by
  have q:a.coeff a.natDegree≠0:=leadingCoeff_ne_zero.mpr nz
  by_contra! p
  rcases eq_or_lt_of_le k with r|r
  ·apply q
   have u:(reflect n a).coeff 0=0:=by simpa only [coeff_zero_eq_eval_zero] using e
   rw[coeff_reflect,revAt_le (Nat.zero_le n),Nat.sub_zero,<-r] at u
   exact u
  apply q
  have u:((reflect n a).derivative).coeff 0=0:=by simpa only [coeff_zero_eq_eval_zero] using f
  rw[coeff_derivative,Nat.zero_add,Nat.cast_zero,zero_add,mul_one,coeff_reflect,
   revAt_le (by omega:1<= n),show n-1=a.natDegree by omega] at u
  exact u
theorem xKB (a:L[X]) (n:ℕ) (k:a.natDegree<= n) (e:n%2=0) (d:a.derivative=0):
  (reflect n a).derivative=0:=by
  have r:=flip a n 0 (by omega) k
  rw[d,reflect_zero,Nat.cast_zero,map_zero,zero_mul,add_zero] at r
  exact (mul_eq_zero.mp r).resolve_left X_ne_zero
end
section
variable {W T:ℕ}
theorem zXc (ct:ChartNative47 D) (j:ℕ):
  ((curve D W T).h).coeff (2*j)=top D W T j:=by
  by_cases bj:j<=2
  ·interval_cases j<;>simp[curve,Curve.h,coeff_C]
  ·have k:(h D).natDegree<2*j:=by have:=ct.hc;omega
   simp[Curve.h,coeff_C,top,coeff_eq_zero_of_natDegree_lt k,
    show j≠0 by omega,show j≠1 by omega,show 2*j≠4 by omega]
theorem zGG (D:ubN) (j:ℕ):
  ((curve D W T).h).coeff (2*j+1)=0:=by
  simp[Curve.h,coeff_C,show 2*j≠3 by omega,show 2*j≠1 by omega]
theorem zt4 (ct:ChartNative47 D) (j:ℕ):
  ((curve D W T).f).coeff (2*j)=bot D W T j/\
  ((curve D W T).f).coeff (2*j+1)=(top D W T j).derivative:=by
  by_cases bj:j<=2
  ·interval_cases j<;>simp[curve,Curve.f,coeff_C]
  ·have k:(h D).natDegree<2*j:=by have:=ct.hc;omega
   have r:(f D).natDegree<2*j:=by have:=ct.fc;omega
   rw[top,bot,coeff_eq_zero_of_natDegree_lt r,coeff_eq_zero_of_natDegree_lt k,
    reflect_zero,reflect_zero,map_zero]
   simp[Curve.f,coeff_C,coeff_X,show 1≠2*j by omega,show j≠0 by omega,show j≠1 by omega,
    show 2*j≠0 by omega,show 2*j≠1 by omega,show 2*j≠3 by omega,
    show 2*j≠4 by omega,show 2*j≠5 by omega]
end
section
variable {W T:ℕ}
theorem zGe (ct:ChartNative47 D) (W T:ℕ):
  (curve D W T).h=infinityChart W T (h D):=by
  apply Polynomial.ext
  intro i
  rw[usI]
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  ·rw[<-two_mul] at e
   rw[e,zXc ct,top]
  rw[e,zGG,(native D j).2.2,reflect_zero]
theorem qb1 (ct:ChartNative47 D) (s:At D W T):
  C X*(curve D W T).f=infinityChart W (T+W-1) (f D)+C (C (W:L))*X*(curve D W T).h:=by
  apply Polynomial.ext
  intro i
  rw[coeff_C_mul,coeff_add,usI,mul_assoc,coeff_C_mul]
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  ·rw[<-two_mul] at e
   rw[e,(zt4 ct j).1,jE9 s]
   have z:(X*(curve D W T).h).coeff (2*j)=0:=by
    cases j with
    | zero=>simp
    | succ j=>rw[show 2*(j+1)=2*j+1+1 by omega,coeff_X_mul,zGG]
   rw[z,mul_zero,add_zero]
  rw[e,(zt4 ct j).2,coeff_X_mul,zXc ct,jqJ s]
theorem qzF (ct:ChartNative47 D) (W T:ℕ):(curve D W T).a≠0:=by
  change top D W T 2≠0
  rw[top,Ne,reflect_eq_zero_iff,show 2*2=4 by decide,<-ct.hc]
  exact leadingCoeff_ne_zero.mpr (fun z=>by have:=ct.hc;rw[z,natDegree_zero] at this;omega)
end
section
variable {W T:ℕ}
theorem zXm (ct:ChartNative47 D) (s:At D W T)
  (w:1048575<= W) (z:¬(curve D W T).Prim):At D W (T-2):=by
  have h:=s.large ct
  have t:=s.1
  have q:=not_or.mp z
  have c (p:BiPoly L) (e:residue p=0) (j:ℕ):(p.coeff j).eval 0=0:=by
   simpa only [residue,coeff_map,coe_evalRingHom,coeff_zero] using congrArg (fun r:L[X]=>r.coeff j) e
  refine ⟨by omega,?_,?_⟩
  ·intro j n
   have a:=c _ (not_not.mp q.2) (2*j)
   have b:=c _ (not_not.mp q.1) (2*j+1)
   rw[zXc ct] at a
   rw[(zt4 ct j).2] at b
   have k:=s.2.1 j n
   have:=spare _ (T-2*j*W) (by omega) n a b
   omega
  intro j n
  have a:=c _ (not_not.mp q.1) (2*j)
  rw[(zt4 ct j).1] at a
  have k:=s.2.2 j n
  have b:=xKB _ (T+W-2*j*W-2) (by omega) (by rw[mul_assoc] at k ⊢;omega) (native D j).2.1
  have u:=spare _ (T+W-2*j*W-2) (by omega) n a (by rw[b,eval_zero])
  omega
theorem least (ct:ChartNative47 D) (ix:ℕ):
  let W:=1048575+ix
  ∃T:ℕ,At D W T/\T<= H D+4*ix+2/\(curve D W T).Prim:=by
  intro W
  obtain ⟨m,e,k⟩:=upper ct ix
  have ex:∃T,At D W T:=⟨m,e⟩
  have u:=Nat.find_spec ex
  refine ⟨_,u,(Nat.find_min' ex e).trans k,?_⟩
  by_contra x
  have q:=Nat.find_min' ex (zXm ct u (by unfold W;omega) x)
  have b:=u.large ct
  unfold W at b
  omega
end
section
variable {W T:ℕ}
theorem zUd (ct:ChartNative47 D) (s:At D W T)
  (w:1048575<= W):
  let v:=curve D W T
  resultant v.f v.h 5 4≠0/\rootMultiplicity 0 (resultant v.f v.h 5 4)+
   (uho D).natDegree+16*W+8 <=9*T:=by
  intro v
  let d:=9*T-16*W-4
  have b:=s.large ct
  have y:(T+W-1)*4+T*5=d+W*(5*4):=by unfold d;omega
  obtain ⟨hc,fc⟩:=s.caps
  have cap:(uho D).natDegree<= d:=by
   have k:=ukp.urX W (T+W-1) T 5 4 (f D) (h D)
    ((u3J _ _ _).mp fc) ((u3J _ _ _).mp hc) ct.fc ct.hc.le
   unfold uho
   unfold d
   omega
  have eq:X^4*resultant v.f v.h 5 4=reflect d (uho D):=by
   have g:=uAUR (f D) (h D) W (T+W-1) T 5 4 d fc hc cap y
   have hd:(curve D W T).h.natDegree<=4:=by
    rw[zGe ct]
    exact (uuZ _ _ _).trans ct.hc.le
   have deg:(C (C (W:L))*X).natDegree+4<=5:=by
    have t:=natDegree_mul_le (p:=C (C (W:L))) (q:=X)
    rw[natDegree_C,natDegree_X] at t
    omega
   rw[<-resultant_C_mul_left,qb1 ct s,mul_comm (C (C _)*X),resultant_add_mul_left _ _ _ _ _ deg hd,
    zGe ct]
   exact g
  have n:X^4*resultant v.f v.h 5 4≠0:=by
   rw[eq,Ne,reflect_eq_zero_iff]
   exact ct.rn
  have t:=rootMultiplicity_mul (x:=0) n
  have p:rootMultiplicity 0 ((X:L[X])^4)=4:=by
   simpa only [reflect_one,natDegree_one,Nat.sub_zero] using
    uuo 1 4 (one_ne_zero:(1:L[X])≠0) (by simp)
  rw[eq,uuo _ _ ct.rn cap,p] at t
  unfold d uho at *
  exact ⟨right_ne_zero_of_mul n,by omega⟩
end
end ug1
namespace ug1
end ug1
open ug1
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlockDarbouxMirror51
section UnitBlockDarbouxMirrorGauge51
section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
section
abbrev u9q:=Planting L (ℕ×L[X]) (L×L)
def zhg (D:ubN) (P Q:K[X]) (v:L):=
 decide (∃i:I,x i=v/\P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i))
def r51 (D:ubN) (P Q:K[X]) (v:L):=udI.ord v (weI D P Q)
def usW (D:ubN) (P Q:K[X]) (B:ℕ) (v:L):=
 zvO (zhg D P Q v) (zko D P Q B v) (r51 D P Q v) B
def utK (D:ubN) (P Q:K[X]) (B:ℕ) (v:L) (plan:Bool):=
 ucH.uco.Grove.earned plan (zhg D P Q v) (r51 D P Q v) (usW D P Q B v)
def zvq (S:ubh D) (i:I):ℕ:=
 (if D.k i=0 then 1252 else if D.k i=1 then 1316 else
  if D.k i=3 then 2543 else if i∈off S then 1856 else 1755)
def u1j (S:ubh D) (v:L):ℕ:=
 if e:∃i:I,x i=v then zvq S e.choose else 0
theorem uAp8 (S:ubh D) (i:I):u1j S (x i)=zvq S i:=by
 unfold u1j
 split
 ·next e=>exact congrArg (zvq S) (wfr (Exists.choose_spec e))
 ·next h=>exact (h ⟨i,rfl⟩).elim
theorem qyh (D:ubN) (P Q:K[X]) (i:I):
  zhg D P Q (x i)=decide (P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)):=by
 unfold zhg
 rw[decide_eq_decide]
 exact ⟨fun ⟨j,h,e⟩=>by rwa [<-wfr h],fun e=>⟨i,rfl,e⟩⟩
theorem jAx (D:ubN) (P Q:K[X]) {v:L} (out:¬∃i:I,x i=v):
  zhg D P Q v=false:=by
 unfold zhg
 simp only[decide_eq_false_iff_not]
 exact fun ⟨i,h,_⟩=>out ⟨i,h⟩
theorem zVh (D:ubN) (P Q:K[X]) (v:L) (σ:L≃ₐ[K]L):
  zhg D P Q (σ v)=zhg D P Q v:=by
  have e (i:I):x i=σ v↔x i=v:=by
   have z:σ (x i)=x i:=σ.commutes _
   exact (show x i=σ v↔σ (x i)=σ v by rw[z]).trans σ.injective.eq_iff
  unfold zhg
  rw[decide_eq_decide]
  exact ⟨fun ⟨i,h,k⟩=>⟨i,(e i).mp h,k⟩,fun ⟨i,h,k⟩=>⟨i,(e i).mpr h,k⟩⟩
end
section
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
abbrev xVo (dL:Hasse (FractionRing L[X])):=
 ∀{g:Curve L} {cap:ℕ} {h f:BiPoly L} (a:Scene g cap h f) (grid:Bool) (n:ℕ)
 (off:Bool) (S:Finset (g.Sect cap)),Scene.inputs g grid n off-> Rack.contract a grid n off dL S
theorem xn1 (D:ubN) (v:L):
  Plane51 ((h D).map (shifted v)) ((f D).map (shifted v)):=by
  have native:=u2T D
  refine movePlane v ⟨?_,?_,?_⟩
  ·rw[h,derivative_map,native.hy,Polynomial.map_zero]
  ·rw[f,<-mapDx,native.fx,Polynomial.map_zero]
  ·rw[f,h,derivative_map,native.fy,mapDx]
include N NL in
theorem xja (D:ubN) (v:L) (u:FractionRing K[X])
  (e:eval₂RingHom φ u D.f0=eval₂RingHom φ u D.f1*d.d1 u):
  let z:=move v (liftRat K L u)
  V(z) ((f D).map (shifted v))=V(z) ((h D).map (shifted v))*dL.d1 z:=by
  intro z
  have e:=congrArg (move v) (congrArg (liftRat K L) e)
  rw[map_mul,urU,urU,(uAA6 N NL u).1,map_mul,move_eval,move_eval,
   (u4s NL v _).1] at e
  exact e
end
section
theorem xx9 {p q:BiPoly L} (h:OrdinaryOrder q 5) (m:OrdinaryOrder (corrected p q) 7):
  OrdinaryOrder p 5:=by
  intro i j k
  have e:=m (i+1) j (by omega)
  rw[corrected,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at e
  cases j with
  | zero=>simpa using e
  | succ j=>
   rwa [coeff_X_mul,h (i+1) j (by omega),add_zero] at e
theorem qCF (ct:ChartNative47 D) (S:ubh D) (i:I) (k:D.k i<=3)
  (g:Curve L) (gf:wpi g.f (sf D i)) (gh:wpi g.h (sh D i)):
  ∃n:ℕ,g.Core n/\(n=3-> OrdinaryOrder (corrected g.f g.h) 5)/\
   (n=4-> decide (i∈off S)=false-> g.a.eval 0≠0->∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5)/\
   bounty true n (decide (i∈off S))<=zvq S i/\(2<= D.k i->3<= n):=by
  by_cases lo:D.k i<=1
  ·obtain ⟨m,shape,a,b,e⟩:=ct.low i lo
   have m2:m<=2:=by omega
   refine ⟨m,⟨(gf.ord (by omega)).mpr a,(gh.ord (by omega)).mpr b,?_,by omega⟩,
    by intro q;omega,by intro q;omega,?_,by omega⟩
   ·rw[gf.ord (by omega:m+1<=8),gh.ord (by omega:m+1<=8)];exact e
   ·simp only[bounty,zvq,ite_true];split_ifs<;>omega
  by_cases two:D.k i=2
  ·obtain ⟨_,a,b,c,ex⟩:=ct.two i two
   have h3:OrdinaryOrder g.h 3:=(gh.ord (by decide:3<=8)).mpr b
   have f3:OrdinaryOrder g.f 3:=(gf.ord (by decide:3<=8)).mpr a
   by_cases four:OrdinaryOrder g.f 4/\OrdinaryOrder g.h 4
   ·refine ⟨4,⟨four.1,four.2,?_,by decide⟩,by simp,?_,?_,by intro;decide⟩
    ·rw[gf.ord (by decide:4+1<=8),gh.ord (by decide:4+1<=8)];exact ex
    ·intro _ off0
     have u:S.isU0 i:=by
      by_contra v
      have o:i∈off S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two.ge,
       fun h=>v (Finset.mem_filter.mp h).2⟩
      simp[o] at off0
     exact uAmt ct S i u g gf gh ⟨four.1,four.2,by
      rw[gf.ord (by decide:4+1<=8),gh.ord (by decide:4+1<=8)];exact ex,by decide⟩
    ·by_cases s:i∈off S<;>simp[bounty,zvq,two,s]
   refine ⟨3,⟨f3,h3,?_,by decide⟩,fun _=>((gf.corr gh).ord (by decide:5<=8)).mpr c,
    by simp,?_,by intro;decide⟩
   ·exact not_and_or.mp four
   ·by_cases s:i∈off S<;>simp[bounty,zvq,two,s]
  have three:D.k i=3:=by omega
  obtain ⟨a,b,c⟩:=ct.three i three
  refine ⟨5,⟨(gf.ord (by decide:5<=8)).mpr (xx9 a c),
   (gh.ord (by decide:5<=8)).mpr a,Or.inr (fun q=>b ((gh.ord (by decide:6<=8)).mp q)),by decide⟩,
   by simp,by simp,by simp[bounty,zvq,three],by intro;decide⟩
theorem target (D:ubN) (v:L):
  ∃(grid:Bool) (z:L),(∀ P Q:K[X],zhg D P Q v=(grid && decide ((P.map ι).eval v=z*(Q.map ι).eval v)))/\
  ∀(S:ubh D) (ct:ChartNative47 D) (k:∀i,D.k i<=3) (g:Curve L),
   g.a≠0-> g.Prim-> resultant g.f g.h 5 4≠0-> wpi g.f (shiftBi v z (f D))-> wpi g.h (shiftBi v z (h D))->
   ∃(n:ℕ) (u:Bool),Scene.inputs g grid n u/\bounty grid n u<= u1j S v/\
    (∀i:I,x i=v->2<= D.k i-> g.Core n/\3<= n):=by
  by_cases e:∃i:I,x i=v
  ·obtain ⟨i,rfl⟩:=e
   refine ⟨true,y D i,?_,?_⟩
   ·intro P Q
    rw[qyh,Bool.true_and,decide_eq_decide]
    unfold N47.y N47.x
    rw[eval_map_apply,eval_map_apply,<-map_mul]
    exact ι.injective.eq_iff.symm
   ·intro S ct k g an hp rn gf gh
    obtain ⟨n,a,c,d,t,b⟩:=qCF ct S i (k i) g gf gh
    refine ⟨n,decide (i∈off S),⟨an,hp,rn,fun _=>⟨a,c,d⟩⟩,by rwa [uAp8],?_⟩
    intro j w
    rw[wfr w];exact fun u=>⟨a,b u⟩
  ·refine ⟨false,0,fun P Q=>by simp only[jAx D P Q e,Bool.false_and],?_⟩
   intro S ct k g an hp rn _ _
   exact ⟨0,false,⟨an,hp,rn,by simp⟩,by simp[bounty],fun i hi=>(e ⟨i,hi⟩).elim⟩
end
section
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
def XeS (D:ubN) (P Q:K[X]) (B:ℕ) (v:L):=
  let r:=r51 D P Q v
  let t:=usW D P Q B v
  3*r<=2*t/\t<=2*r/\(∀i:I,x i=v->2<= D.k i-> zhg D P Q v=true->3<= r)
def uBQN (D:ubN) (P Q:K[X]) (B:ℕ) (v:L) (a:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L)
  (dL:Hasse (FractionRing L[X])):=
 XeS D P Q B v/\∀plan:Bool,0< utK D P Q B v plan-> (a plan).pays
    ((h D).map (shifted v)) ((f D).map (shifted v)) dL
    (move v (liftRat K L (φ P/φ Q))) (utK D P Q B v plan) (usW D P Q B v)
variable {v:L} {B:ℕ} {grid:Bool} {z:L} {g:Curve L}
theorem Vb1 {P Q:K[X]}
  (hv:zhg D P Q v=(grid && decide ((P.map ι).eval v=z*(Q.map ι).eval v)))
  (s:g.Sect B) (h:s.P.eval 0=0↔(P.map ι).eval v=z*(Q.map ι).eval v):
  zhg D P Q v=whM grid s.P:=by
 rw[hv,whM,<-h]
include N NL in
theorem works (P Q:K[X]) (s:g.Sect B) (hp:g.Prim) (h:zhg D P Q v=whM grid s.P)
  (r:s.r=r51 D P Q v) (M:∀j,s.M j=zko D P Q B v j)
  {n:ℕ} (size:∀i:I,x i=v->2<= D.k i-> g.Core n/\3<= n)
  (scene:Scene g B ((N47.h D).map (shifted v)) ((f D).map (shifted v)))
  (y:high (8*B+100) (move v (liftRat K L (φ P/φ Q))-ψ (scene.point s)))
  (e:eval₂RingHom φ (φ P/φ Q) D.f0=eval₂RingHom φ (φ P/φ Q) D.f1*d.d1 (φ P/φ Q))
  {a:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L} {T:Finset (g.Sect B)} (hs:s∈T)
  (ok:Rack.built a grid scene dL T):
  uBQN D P Q B v a dL:=by
  have ht:usW D P Q B v=zvO (whM grid s.P) s.M s.r B:=by
   rw[usW,h,<-r,<-funext M]
  have b:=uBDa (whM grid s.P) s hp
  constructor
  ·unfold XeS
   dsimp only
   rw[<-r,ht,h]
   refine ⟨b.1,b.2,?_⟩
   intro i hv hk hit
   have hh:s.P.eval 0=0:=(decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2)
   obtain ⟨k,j⟩:=size i hv hk
   have e:=s.step 0
   rw[s.zero,k.first s hh] at e
   have:=s.leR (0+1)
   omega
  ·intro plan
   rw[utK,h,ht,<-r]
   intro pos
   apply ok s hs _ (xja NL N D v _ e) y _ plan
   by_contra! h
   have no:whM grid s.P=false:=by simp at h;exact h.1
   unfold Grove.earned at pos
   rw[no] at pos b
   have hz:s.r=0:=by omega
   have c:zvO false s.M s.r B=0:=by omega
   rw[c,hz] at pos
   simp at pos
include N NL in
theorem xLo (ct:ChartNative47 D) (S:ubh D) (k:∀i,D.k i<=3) (B:ℕ)
  (U:Finset K) (P Q:K-> K[X]) (v:L)
  (qn:∀j∈U,((Q j).map ι).eval v≠0)
  (c:∀j∈U,liftC D (P j) (Q j)=0/\weI D (P j) (Q j)≠0)
  (cap:∀j∈U,r51 D (P j) (Q j) v<= B)
  (graph:∀j∈U,eval₂RingHom φ (φ (P j)/φ (Q j)) D.f0 =
     eval₂RingHom φ (φ (P j)/φ (Q j)) D.f1*d.d1 (φ (P j)/φ (Q j)))
  (load:xVo dL):
  ∃a:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L,29*(a false).cost+21*(a true).cost<=
   50*(u1j S v+64*rootMultiplicity v (uho D))/\
    ∀j∈U,uBQN D (P j) (Q j) B v a dL:=by
  obtain ⟨grid,z,hh,stamp⟩:=target D v
  obtain ⟨g,an,hp,rn,e,gf,gh,b⟩:=uArd ct v z U P Q B qn c cap
  obtain ⟨n,o,input,price,size⟩:=stamp S ct k g an hp rn (zDg gf) (zDg gh)
  rw[uBF2] at gf gh
  let scene:Scene g B ((h D).map (shifted v)) ((f D).map (shifted v)):=
   ⟨z,xn1 D v,ufD.root51,gf,gh⟩
  choose s r h0 hv m using fun j:U=>b j.val j.property
  let T:=U.attach.image s
  obtain ⟨a,t,d⟩:=load scene grid n o T input
  refine ⟨a,t.trans (Nat.mul_le_mul_left _ (Nat.add_le_add price (by rw[e]))),?_⟩
  intro j hj
  let i:U:=⟨j,hj⟩
  exact works NL N (P j) (Q j) (s i) hp (Vb1 (hh _ _) _ (hv i))
   (r i) (m i) size scene (h0 i) (graph j hj) (Finset.mem_image_of_mem s (Finset.mem_attach U i)) d
end
section
def edge (v:Σ _:L,L):L×L:=(v.fst,v.snd)
theorem xC9:Function.Injective edge:=by
 rintro ⟨x,y⟩ ⟨a,b⟩ e
 have t:x=a:=congrArg Prod.fst e
 have q:y=b:=congrArg Prod.snd e
 subst a b
 rfl
def gather (W:Finset L) (a:L-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L):u9q where
  rows:=(W.sigma (fun v=>(a v).roots)).map ⟨edge,xC9⟩
  site:=Prod.fst
  plot:=fun v=>(a v.1).bed v.2
theorem uAwD (W:Finset L) (a:L-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L):
  (gather W a).cost = ∑v∈W,(a v).cost:=by
  rw[Planting.cost,gather]
  simp only[Finset.sum_map,Finset.sum_sigma]
  rfl
theorem uCIA (W:Finset L) (a:L-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) {h f:BiPoly L} {v:L} (hv:v∈W)
  {z:EL} {m t:ℕ} (e:(a v).pays (h.map (shifted v)) (f.map (shifted v)) dL (move v z) m t):
  (gather W a).provides h f dL z v m t:=by
  obtain ⟨k,hk,p⟩:=e
  exact ⟨(v,k),Finset.mem_map.mpr ⟨⟨v,k⟩,Finset.mem_sigma.mpr ⟨hv,hk⟩,rfl⟩,rfl,p⟩
theorem qlu (D:ubN) (P Q:K[X]) (B:ℕ) (v:L) (σ:L≃ₐ[K]L):
  usW D P Q B (σ v)=usW D P Q B v:=by
  have e:zko D P Q B (σ v)=zko D P Q B v:=funext fun j=>uCWx D P Q B v j σ
  rw[usW,usW,e,zVh,r51,r51,udI.ord,udI.ord,uAjI]
theorem qLu (D:ubN) (P Q:K[X]) (B:ℕ) (v:L) (σ:L≃ₐ[K]L) (plan:Bool):
  utK D P Q B (σ v) plan=utK D P Q B v plan:=by
  rw[utK,utK,zVh,qlu,r51,r51,udI.ord,udI.ord,uAjI]
theorem uCH9 (D:ubN) (P Q:K[X]) (B:ℕ) (W:Finset L)
  (closed:∀σ:L≃ₐ[K]L,∀v∈W,σ v∈W) (r:K[X]) (opn:∀v∈W,(r.map ι).eval v≠0)
  (a:L-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (plan:Bool)
  (serve:∀v∈W,0< utK D P Q B v plan-> (a v).pays
    ((h D).map (shifted v)) ((f D).map (shifted v)) dL
    (move v (liftRat K L (φ P/φ Q))) (utK D P Q B v plan) (usW D P Q B v)):
  (gather W a).provided D.f1 D.f0 r dL (φ P/φ Q)
    (∑v∈W,utK D P Q B v plan) (∑v∈W,usW D P Q B v):=by
  let T:=W.filter (fun v=>0< utK D P Q B v plan)
  have hw:T⊆W:=Finset.filter_subset _ _
  let b:Bill K L:=⟨T,fun v=>utK D P Q B v plan,usW D P Q B,by
   intro σ v hv
   obtain ⟨hl,hm⟩:=Finset.mem_filter.mp hv
   have e:=qLu D P Q B v σ plan
   exact ⟨Finset.mem_filter.mpr ⟨closed _ _ hl,e.symm ▸ hm⟩,e,qlu D P Q B v σ⟩⟩
  refine ⟨b,⟨fun v hv=>opn v (hw hv),?_,?_⟩,?_⟩
  ·apply le_of_eq
   symm
   refine Finset.sum_subset hw ?_
   intro v hv hn
   by_contra p
   exact hn (Finset.mem_filter.mpr ⟨hv,Nat.pos_of_ne_zero p⟩)
  ·dsimp only[b]
   exact Finset.sum_le_sum_of_subset hw
  ·dsimp only[b]
   intro v hv
   exact uCIA W a (h:=h D) (f:=f D) (z:=liftRat K L (φ P/φ Q)) (hw hv) (serve v (hw hv) (Finset.mem_filter.mp hv).2)
end
section
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
include N NL in
theorem fill (ct:ChartNative47 D) (S:ubh D) (k:∀i,D.k i<=3) (B:ℕ)
  (U:Finset K) (P Q:K-> K[X]) (r:K[X]) (W:Finset L)
  (closed:∀σ:L≃ₐ[K]L,∀v∈W,σ v∈W) (opn:∀v∈W,(r.map ι).eval v≠0)
  (qn:∀v∈W,∀j∈U,((Q j).map ι).eval v≠0)
  (c:∀j∈U,liftC D (P j) (Q j)=0/\weI D (P j) (Q j)≠0)
  (cap:∀v∈W,∀j∈U,r51 D (P j) (Q j) v<= B)
  (graph:∀j∈U,eval₂RingHom φ (φ (P j)/φ (Q j)) D.f0 =
     eval₂RingHom φ (φ (P j)/φ (Q j)) D.f1*d.d1 (φ (P j)/φ (Q j)))
  (load:xVo dL):
  ∃F:Bool-> u9q,
   29*(F false).cost+21*(F true).cost<=50*∑v∈W,(u1j S v+64*rootMultiplicity v (uho D))/\
   (∀j∈U,∀v∈W,XeS D (P j) (Q j) B v)/\
   (∀j∈U,∀plan,(F plan).provided D.f1 D.f0 r dL (φ (P j)/φ (Q j))
    (∑v∈W,utK D (P j) (Q j) B v plan) (∑v∈W,usW D (P j) (Q j) B v)):=by
  let empty:Stamp L:=⟨0,0,0,0,0,0,0⟩
  let base:Garden L (ℕ×L[X]):=⟨∅,fun _=>empty,fun _=>empty,by simp,by simp,0,0,by simp⟩
  letI:Nonempty (_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L):=⟨∅,fun _=>base⟩
  choose! a fee work using fun v hv=>xLo NL N ct S k B U P Q v (qn v hv) c (cap v hv) graph load
  refine ⟨fun plan=>gather W (fun v=>a v plan),?_,
   fun j hj v hv=>(work v hv j hj).1,?_⟩
  ·rw[uAwD,uAwD,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,Finset.mul_sum]
   exact Finset.sum_le_sum fee
  ·intro j hj plan
   exact uCH9 D (P j) (Q j) B W closed r opn (fun v=>a v plan) plan
    (fun v hv=>(work v hv j hj).2 plan)
end
end ugI
end
end
section
set_option maxHeartbeats 180000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
structure u1X (B:ℕ) (u:L[X]):Prop where
 un:u≠0
 unit:u.eval 0=1
 eig:u.derivative=0
 jet:X^(8*B+100)∣u-1
theorem uBdb (B:ℕ) (U:Finset K) (Q:K-> L[X]) (qn:∀j∈U,(Q j).eval 0≠0):
  ∃u,u1X B u/\∀j∈U,Q j∣u:=by
 let w:=∏j∈U,Q j
 have n:w.eval 0≠0:=by
  change evalRingHom 0 (∏j∈U,Q j)≠0
  rw[map_prod]
  exact Finset.prod_ne_zero_iff.mpr qn
 have cp:IsCoprime (X:L[X]) w:=by
  simpa only [C_0,sub_zero] using ((irreducible_X_sub_C (0:L)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp n))
 obtain ⟨r,s,e⟩:=cp.pow_left (m:=8*B+100)
 let u:=(s*w)^2
 have h:u.eval 0=1:=by
  have t:=congrArg (fun p:L[X]=>p.eval 0) e
  have v:(s*w).eval 0=1:=by simpa using t
  unfold u
  rw[eval_pow,v,one_pow]
 have z:X^(8*B+100)∣u-1:=⟨-r*(s*w+1),by unfold u;linear_combination (s*w+1)*e⟩
 refine ⟨u,⟨fun l=>by simp[l] at h,h,?_,z⟩,?_⟩
 ·unfold u
  rw[sq,derivative_mul,mul_comm (s*w),CharTwo.add_self_eq_zero]
 intro j hj
 exact dvd_pow (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q hj) s) (by decide)
theorem uBde (B:ℕ) (U:Finset K) (y:K-> EL) (reg:∀ j∈U,high 0 (y j)):
 ∃u,u1X B u/\∀j∈U,∃P:L[X],ψ P=ψ u*y j/\high (8*B+100) (y j-ψ P):=by
 choose! A Q qn q using reg
 obtain ⟨u,e,d⟩:=uBdb B U Q qn
 refine ⟨u,e,?_⟩
 intro j hj
 obtain ⟨b,be⟩:=d j hj
 have v:ψ (b*A j)=ψ u*y j:=by
  rw[be,mul_comm (Q j),map_mul,map_mul,mul_assoc,q _ hj,pow_zero,one_mul]
 refine ⟨_,v,?_⟩
 obtain ⟨a,p⟩:=e.jet
 refine ⟨-a*A j,Q j,qn j hj,?_⟩
 have f:(Q j)*(b*A j)=u*A j:=by rw[be,mul_assoc]
 have z:A j-Q j*(b*A j)=X^(8*B+100)*(-a*A j):=by
  rw[f,<-mul_assoc,<-neg_mul_eq_mul_neg,<-p]
  ring
 rw[<-z,map_sub,map_mul ψ (Q j),mul_sub,q _ hj,pow_zero,one_mul]
end ugI
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
section
def remodel (v:Curve L) (u:L[X]):Curve L:=
 ⟨v.a,v.b*u^2,v.c*u^4,v.u*u,v.v*u^3,v.w*u^5⟩
namespace u1X
variable {B:ℕ} {u:L[X]} (e:u1X B u) (v:Curve L)
include e
theorem maps:
  (remodel v u).h.comp (C u*X)=C (u^4)*v.h/\
  (remodel v u).f.comp (C u*X)=C (u^5)*v.f:=by
  simp only[remodel,Curve.h,Curve.f,add_comp,mul_comp,C_comp,pow_comp,X_comp,
    derivative_mul,derivative_pow,e.eig,mul_zero,add_zero,map_mul,map_pow]
  constructor<;>ring
theorem result (rn:resultant v.f v.h 5 4≠0):
  let g:=remodel v u
  resultant g.f g.h 5 4≠0/\
   rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity 0 (resultant v.f v.h 5 4):=by
  intro g
  have r:=uAWr g.f g.h 5 4 u e.un
  have d:resultant g.f g.h 5 4=u^20*resultant v.f v.h 5 4:=by
   rw[(e.maps v).2,(e.maps v).1,resultant_C_mul_left,resultant_C_mul_right] at r
   apply mul_left_cancel₀ (pow_ne_zero 20 e.un)
   rw[show u^20*resultant g.f g.h 5 4=_ from r.symm]
   ring
  have n:=mul_ne_zero (pow_ne_zero 20 e.un) rn
  rw[d,rootMultiplicity_mul n,rootMultiplicity_eq_zero (by simp[IsRoot,e.unit]),zero_add]
  exact ⟨n,rfl⟩
end u1X
end
section
variable {B:ℕ} {u:L[X]} (e:u1X B u) (v:Curve L)
include e
theorem u1X.cut {a b:BiPoly L} {n:ℕ} (d:a.comp (C u*X)=C (u^n)*b):
  bcut (a-b) (8*B+100):=by
  unfold bcut
  rw[<-map_pow]
  refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro j
  have z:=congrArg (fun p:BiPoly L=>p.coeff j) d
  rw[comp_C_mul_X_coeff,coeff_C_mul] at z
  rw[coeff_sub,show a.coeff j-b.coeff j=(u^n-1)*b.coeff j-(u^j-1)*a.coeff j by linear_combination z]
  exact dvd_sub (dvd_mul_of_dvd_left (uAkV e.jet n) _) (dvd_mul_of_dvd_left (uAkV e.jet j) _)
theorem u1X.prim (p:v.Prim):(remodel v u).Prim:=by
  rw[Curve.Prim,(zDg (e.cut (e.maps v).1)).res,(zDg (e.cut (e.maps v).2)).res]
  exact p
theorem u1X.ev {a b:BiPoly L} {n:ℕ} (d:a.comp (C u*X)=C (u^n)*b)
  {P:L[X]} {y:EL} (t:ψ P=ψ u*y):ψ (a.eval P)=ψ u^n*V(y) b:=by
  have k:=congrArg (V(y)) d
  simp only[coe_eval₂RingHom,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X,map_pow,<-t] at k
  rw[eval₂_at_apply,<-map_pow C,eval₂_C,map_pow] at k
  exact k
end
end ugI
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
theorem uD0g {p a:L[X]} {u:EL} {r:ℕ} (e:ψ p=ψ a*u) (an:a.eval 0≠0)
  (hr:high r u) (hn:¬high (r+1) u):
  p≠0/\rootMultiplicity 0 p=r:=by
  have n:p≠0:=by
   intro z
   apply hn
   rw[z,map_zero] at e
   have m:ψ a≠0:=(_root_.map_ne_zero_iff ψ (IsFractionRing.injective L[X] EL)).mpr
    (fun w=>an (by rw[w,eval_zero]))
   rw[(mul_eq_zero.mp e.symm).resolve_left m]
   exact high.vanish _
  refine ⟨n,le_antisymm ?_ ?_⟩
  ·by_contra! h
   obtain ⟨b,v⟩:=(cut_ord (n:=r+1) n).mpr h
   apply hn
   exact ⟨b,a,an,e.symm.trans (congrArg ψ v)⟩
  obtain ⟨b,q,qn,v⟩:=hr
  have z:q*p=a*(X^r*b):=by
   apply IsFractionRing.injective L[X] EL
   rw[map_mul,map_mul,e,<-v,mul_left_comm]
  have cop:IsCoprime X q:=by
   simpa only [C_0,sub_zero] using ((irreducible_X_sub_C (0:L)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp qn))
  apply (cut_ord n).mp
  exact (cop.pow_left (m:=r)).dvd_of_dvd_mul_left (by
   rw[z]
   exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
include NL in
theorem uBDh (v:Curve L) (prim:v.Prim) (an:v.a≠0) (rn:resultant v.f v.h 5 4≠0)
  (U:Finset K) (y:K-> EL) (r:K->ℕ) (B:ℕ)
  (reg:∀ j∈U,high 0 (y j))
  (graph:∀j∈U,V(y j) v.f=V(y j) v.h*dL.d1 (y j))
  (hr:∀j∈U,high (r j) (V(y j) v.h))
  (he:∀j∈U,¬high (r j+1) (V(y j) v.h))
  (cap:∀j∈U,r j<= B):
  ∃g:Curve L,g.a≠0/\g.Prim/\resultant g.f g.h 5 4≠0/\
   rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity 0 (resultant v.f v.h 5 4)/\
   bcut (g.f-v.f) (8*B+100)/\bcut (g.h-v.h) (8*B+100)/\
   ∀j∈U,∃s:g.Sect B,s.r=r j/\high (8*B+100) (y j-ψ s.P):=by
  obtain ⟨u,e,g⟩:=uBde B U y reg
  have m:=e.maps v
  obtain ⟨n,d⟩:=e.result v rn
  refine ⟨remodel v u,an,e.prim v prim,n,d,e.cut m.2,e.cut m.1,?_⟩
  intro j hj
  obtain ⟨P,t,z⟩:=g j hj
  have h:=e.ev m.1 t
  have f:=e.ev m.2 t
  have hh:ψ ((remodel v u).h.eval P)=ψ (u^4)*V(y j) v.h:=by rw[map_pow];exact h
  obtain ⟨hn,rp⟩:=uD0g hh (by rw[eval_pow,e.unit,one_pow];exact one_ne_zero) (hr _ hj) (he _ hj)
  have test:(remodel v u).f.eval P=(remodel v u).h.eval P*P.derivative:=by
   apply IsFractionRing.injective L[X] EL
   have dp:ψ P.derivative=ψ u*dL.d1 (y j):=by
    have b:=congrArg dL.d1 t
    rw[NL.map1,hasseDeriv_one,dL.m1,NL.map1,hasseDeriv_one,e.eig,map_zero,zero_mul,add_zero] at b;exact b
   rw[f,map_mul,h,dp,graph _ hj]
   ring
  exact ⟨⟨P,hn,test,rp.le.trans (cap _ hj)⟩,rp,z⟩
end ugI
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlockDarbouxMirrorGauge51
end
section
section UnitFourthNatPass48
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
open udl
theorem uAt7 (A:Finset I) (y:I-> K):
  ∃Yu:K[X],Yu.derivative=0/\∀i∈A,Yu.eval (BinaryIRSProfile.domain i)=y i:=by
 have sq:Function.Surjective (fun z:K=>z^2):=by
  apply Finite.surjective_of_injective
  intro x z eq
  change x^2=z^2 at eq
  apply sub_eq_zero.mp
  refine eq_zero_of_pow_eq_zero (n:=2) ?_
  linear_combination eq+(z^2-x*z)*CharTwo.two_eq_zero (R:=K)
 choose h he using fun i=>sq (y i)
 let Yu:=Lagrange.interpolate A BinaryIRSProfile.domain h
 refine ⟨Yu^2,uc9 _,?_⟩
 intro i hi
 have v:Yu.eval (BinaryIRSProfile.domain i)=h i:=
  Lagrange.eval_interpolate_at_node h BinaryIRSProfile.domain.injective.injOn hi
 rw[eval_pow,v];exact he i
theorem uB7i (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1\/q=2)
  {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t) (sz:7<= V.card)
  (a₀:K):
  let M:=loc (sites g (normalize v.t))
  ∃Yu W:K[X],Yu.derivative=0/\IsCoprime v.t W/\
  ∀z∈V,∃G:K[X],u.umv a₀ z=(C (a₀^q)+C (z^q))*W+v.t*(p.r z*Yu+M*G):=by
 let A:=sites g (normalize v.t)
 obtain ⟨Yu₀,d₀,h₀⟩:=uAt7 A u₀
 obtain ⟨Yu₁,d₁,h₁⟩:=uAt7 A u₁
 let Yu:=Yu₀+C (a₀^q)*Yu₁
 let W:=v.V+v.t*(p.r a₀*Yu₁+p.r₁*Yu)
 refine ⟨Yu,W,by simp only[Yu,map_add,derivative_mul,derivative_C,d₀,d₁,mul_zero,zero_mul,zero_add],v.cop.add_mul_left_right _,?_⟩
 intro z hz
 let d:=x.d z (u.good z (sub hz)).mem
 have fit:loc A∣w.P z-(Yu₀+C (z^q)*Yu₁):=by
  rw[<-pow_one (loc A)]
  apply umV
  intro i hi
  have H:=(zGQ d (charges u x hq (sub hz) (rt z hz)) i hi V (by omega)).1
  rw[<-d.fitSet,d.fullFits] at H
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  rw[IsRoot.def,eval_sub,eval_add,eval_mul,eval_C,h₀ _ hi,h₁ _ hi,x.msg _ (u.good z (sub hz)).mem]
  exact sub_eq_zero.mpr (H.trans (d.received i))
 obtain ⟨Q,eq⟩:=fit
 refine ⟨p.r a₀*Q,?_⟩
 change u.umv a₀ z=_+v.t*(p.r z*Yu+loc A*(p.r a₀*Q))
 rw[LinearJet.Pencil.Reduced.Equiv.umv,sub_eq_iff_eq_add.mp eq]
 have r:p.r z=p.r a₀+(C (a₀^q)+C (z^q))*p.r₁:=by
  unfold LinearJet.Pencil.r LinearJet.x
  linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X])
 rw[r]
 unfold W Yu LinearJet.Pencil.Reduced.Equiv.denom LinearJet.Pencil.Reduced.u LinearJet.x
 linear_combination -(C (a₀^q)+C (z^q))*p.r₁*v.t*(Yu₀+C (a₀^q)*Yu₁)*CharTwo.two_eq_zero (R:=K[X]) -
  C (a₀^q)*p.r a₀*v.t*Yu₁*CharTwo.two_eq_zero (R:=K[X])
end T47
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open udl uhr
theorem uB7h (x:Pin f w g P Az) {a₀:K} (h₀:a₀∈u.V) (hq:q=1\/q=2) (rt:IsCoprime (p.r a₀) v.t)
  {V:Finset K} (sub:V⊆u.V) (rtV:∀z∈V,IsCoprime (p.r z) v.t) (sz:7<= V.card)
  (th:loc (sites g (normalize v.t))∣v.t)
  (xc:loc (sites g (normalize v.t))∣(x.d a₀ (u.good a₀ h₀).mem).D.gj 0)
  (m₀:p.r₀.derivative=0) (m₁:p.r₁.derivative=0):
  ∃ node:wlA (x.d a₀ (u.good a₀ h₀).mem).D v.t (loc (sites g (normalize v.t))),node.L0=0:=by
 let d:=x.d a₀ (u.good a₀ h₀).mem
 let h:=loc (sites g (normalize v.t))
 obtain ⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.uA2j x h₀ hq rt
 have gg:=(charges u x hq h₀ rt).zS4 (th.trans (normalize_associated _).symm.dvd) xc
 have div (a:K[X]) (da:v.t^2∣(v.t*H*a).derivative):h∣a:=by
  have d:=th.trans (uw3 v.tn cH da dc)
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right xc a.derivative)).mp d)
 have xa:=div A da
 have xb:=div B db
 have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t*h∣(v.t*Q).derivative:=by
  rw[show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
  apply (cH.mul_left (cH.of_isCoprime_of_dvd_left th)).dvd_of_dvd_mul_left
  exact (dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
   ((show v.t*h∣v.t^2 by rw[pow_two];exact mul_dvd_mul (dvd_refl _) th).trans q)
 have tr₀ (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative):v.t∣v.t.derivative*Q:=by
  have dr:=(dvd_mul_right v.t h).trans (tr Q k q)
  rw[derivative_mul] at dr
  exact (dvd_add_left (dvd_mul_right _ _)).mp dr
 obtain ⟨yu,W,d₀,cW,lab⟩:=T47.uB7i u x hq sub rtV sz a₀
 let a:Fin 7 ↪ ↥V:=(Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(a l).val
 let m:=fun l:Fin 7=>u.umv a₀ (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (k l:Fin 7) (hkl:k≠l):IsCoprime (v.t^2*h) (m l*n k-m k*n l):=by
  have e:=u.uAhh a₀ hq rt (a:=z l) (b:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
  exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left th)
 let R:=p.r a₀
 have WC:IsCoprime v.t (R*W):=rt.symm.mul_right cW
 have graph (k:Fin 7):v.t^6*h∣liftC d.D (m k) (n k*v.t):=by
  rw[<-x.cform p a₀ (u.good a₀ h₀).mem (m k) (n k*v.t)]
  unfold m n z
  change v.t^6*h∣p.con w a₀ (u.umv a₀ (a k).val) (u.denom (a k).val)
  rw[u.uAlq x h₀ (sub (a k).property)]
  exact dvd_zero _
 have ok (k:Fin 7):=T47.uCV2 d.D v.t R W p.r₁ A B M E yu h m n k ea eb pm pe v.tn
  (graph k) xa xb xc (tr _ xa da) (tr _ xb db) (tr _ xc dc)
  (tr₀ _ xc dc) (tr₀ _ xa da) (tr₀ _ xb db)
  (lab _ (a k).property).choose (C (a₀^q)+C ((z k)^q))
  (by simp only[map_add,derivative_C,zero_add]) (lab _ (a k).property).choose_spec
  (by unfold n R Pencil.r LinearJet.x;linear_combination -C (a₀^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have sols:=T47.solve m n _ _ cop ok
 have one (Q:K[X]) (p:v.t^2*h∣v.t*Q):v.t*h∣Q:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-mul_assoc,<-pow_two])
 have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*yu:=by
  apply (WC.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
  rw[<-mul_assoc];exact sols 0
 have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
  rw[<-add_comm (R.derivative*p.r₁),<-derivative_mul,ukK]
 refine ⟨⟨A,B,M,E,R*W,_,yu,ea,eb,pm,pe,WC,ld,d₀,
  sols 5,sols 3,sols 1,zero,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩,?_⟩
 change R*p.r₁.derivative+R.derivative*p.r₁=0
 simp only[R,Pencil.r,LinearJet.x,map_add,derivative_mul,m₀,m₁,derivative_C,zero_mul,mul_zero,zero_add]
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7 ub7.Fixed
namespace udl
noncomputable section
section
set_option maxHeartbeats 1100000
variable {t:K[X]}
theorem uB7m {W:Finset I} {P:K[X]} (fl:P.derivative=0) (dv:loc W∣P):
  loc W^2∣P:=by
 apply umV
 intro i hi
 obtain ⟨Q,hq⟩:=(loc_factor i W hi).trans dv
 rw[hq,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul] at fl
 rw[hq,pow_two]
 exact mul_dvd_mul (dvd_refl _) ⟨-Q.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left fl⟩
theorem uAt8 {W:Finset I} {P ZZ:K[X]} (fl:P.derivative=0) (zd:ZZ.derivative=0) (nz:ZZ≠0)
  (dv:ZZ*loc W∣P):ZZ*loc W^2∣P:=by
 obtain ⟨Q,hq⟩:=(dvd_mul_right _ _).trans dv
 rw[hq,derivative_mul,zd,zero_mul,zero_add] at fl
 rw[hq] at dv ⊢
 exact mul_dvd_mul (dvd_refl _) (uB7m ((mul_eq_zero.mp fl).resolve_left nz)
  ((mul_dvd_mul_iff_left nz).mp dv))
structure zCU (D:ubN) (t E:K[X]) where
 g:K[X]
 A:K[X]
 B:K[X]
 C₀:K[X]
 ρ:K[X]
 y:K[X]
 cop:IsCoprime t C₀
 a:D.gj 2=t^4*(g*A)
 b:D.gj 1=t^2*(g*B)
 c:D.gj 0=g*C₀
 l:E^2∣Mi D 0-ρ*y*C₀
 m:t^2*E^2∣Mi D 1-t^2*(ρ*y*B)
 n:t^4*E^2∣Mi D 2-t^4*(ρ*y*A)
 da:t*E^2∣(g*A).derivative-ρ*A
 db:t*E^2∣(g*B).derivative-ρ*B
 dc:t*E^2∣(g*C₀).derivative-ρ*C₀
theorem uB7l {U:Finset I} (tn:t≠0) (jet:wlA D t (loc U)) (ln:jet.L0=0) (et:loc U∣t)
  (simple:∀x:L₀,zmap x t=0->zmap x (D.gj 0)=0->zmap x (D.gj 0).derivative≠0):
  Nonempty (zCU D t (loc U)):=by
 obtain ⟨A,B,m,n,H,W,y,ha,hb,hm,hn,cp,_,yd,da,db,dc,pl,pm,pn,pk⟩:=jet
 change W=0 at ln
 have cop:=cp.mul_left (cp.of_isCoprime_of_dvd_left et)
 rw[ln,zero_mul,add_zero] at pm pn
 replace pm:=cop.dvd_of_dvd_mul_left pm
 replace pn:=cop.dvd_of_dvd_mul_left pn
 let g:=EuclideanDomain.gcd t (D.gj 0)
 have gt:g∣t:=EuclideanDomain.gcd_dvd_left _ _
 have gc:g∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
 have gg:IsCoprime g (D.gj 0).derivative:=by
  apply (zcop _ _).mpr
  intro x
  by_cases h:zmap x g=0
  ·have van {p:K[X]} (d:g∣p):zmap x p=0:=by obtain ⟨u,rfl⟩:=d;rw[map_mul,h,zero_mul]
   exact .inr (simple x (van gt) (van gc))
  exact .inl h
 have div (a:K[X]) (da:t^2*loc U∣(t*H*a).derivative):g∣a:=by
  have d:=gt.trans (uhr.uw3 tn cp ((dvd_mul_right _ _).trans da) ((dvd_mul_right _ _).trans dc))
  rw[derivative_mul] at d
  exact gg.dvd_of_dvd_mul_right ((dvd_add_right (dvd_mul_of_dvd_right gc a.derivative)).mp d)
 obtain ⟨a,rfl⟩:=div A da
 obtain ⟨b,rfl⟩:=div B db
 obtain ⟨c,hc⟩:=gc
 have cg:IsCoprime t c:=by
  apply (zcop _ _).mpr
  intro x
  by_contra! h
  have cn:zmap x (D.gj 0)=0:=by rw[hc,map_mul,h.2,mul_zero]
  have gn:zmap x g=0:=by
   unfold g
   rw[EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,h.1,cn]
   ring
  apply simple x h.1 cn
  rw[hc,derivative_mul,map_add,map_mul,map_mul,h.2,gn]
  ring
 rw[hc] at dc pl
 have dh:t∣(t*H).derivative*g:=by
  apply cg.dvd_of_dvd_mul_right
  rw[mul_assoc]
  rw[derivative_mul] at dc
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right t H) (g*c).derivative)).mp
   ((dvd_pow_self _ (by decide:2≠0)).trans ((dvd_mul_right _ _).trans dc))
 obtain ⟨L,hl⟩:=dh
 obtain ⟨U₁,V,uv⟩:=cp.mul_left (show IsCoprime (loc U^2) H from (cp.of_isCoprime_of_dvd_left et).pow_left)
 have inv (p r:K[X]) (d:t*(loc U)^2∣H*p+r):t*(loc U)^2∣p-(-V)*r:=by
  rw[show p-(-V)*r=V*(H*p+r)+t*(loc U)^2*(U₁*p) by linear_combination -p*uv]
  exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_right _ _)
 let ρ:=-V*L
 have der (p:K[X]) (dp:t^2*loc U∣(t*H*(g*p)).derivative):t*loc U^2∣(g*p).derivative-ρ*p:=by
  replace dp:=uAt8 (ukK _) (uc9 _) (pow_ne_zero _ tn) dp
  rw[derivative_mul,<-mul_assoc (t*H).derivative g,hl,pow_two,add_comm]
   at dp
  rw[mul_assoc t H,mul_assoc t L,<-mul_add,mul_assoc t t] at dp
  unfold ρ;rw[mul_assoc (-V) L]
  exact inv _ _ ((mul_dvd_mul_iff_left tn).mp dp)
 have gen (i:Fin 3) (ZZ p:K[X]) (zd:ZZ.derivative=0) (nz:ZZ≠0)
   (hp:t*loc U^2∣(g*p).derivative-ρ*p)
   (di:ZZ*loc U∣Mi D i+ZZ*((g*p).derivative*y)):
   ZZ*loc U^2∣Mi D i-ZZ*(ρ*y*p):=by
  have d:derivative (Mi D i+ZZ*((g*p).derivative*y))=0:=by
   have m0:derivative (Mi D i)=0:=uif _
   have fd:derivative ((g*p).derivative*y)=0:=by rw[derivative_mul,ukK,yd];ring
   rw[map_add,m0,derivative_mul,zd,fd]
   ring
  have e:=uAt8 d zd nz di
  have eo:loc U^2∣(g*p).derivative-ρ*p:=(dvd_mul_left _ _).trans hp
  convert dvd_sub e (mul_dvd_mul (dvd_refl ZZ) (dvd_mul_of_dvd_left eo y)) using 1
  linear_combination -ZZ*ρ*y*p*CharTwo.two_eq_zero (R:=K[X])
 refine ⟨⟨g,a,b,c,ρ,y,cg,ha,hb,hc,?_,?_,?_,der _ da,der _ db,der _ dc⟩⟩
 ·simpa only [one_mul] using gen 0 1 c derivative_one one_ne_zero (der _ dc)
   (by simpa only [one_mul] using pl)
 ·apply gen 1 (t^2) b (uc9 _) (pow_ne_zero _ tn) (der _ db)
  rw[hm,pow_two,mul_assoc t t,mul_assoc t t,<-mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pm)
 ·apply gen 2 (t^4) a (ufG _) (pow_ne_zero _ tn) (der _ da)
  rw[hn,show t^4=t^3*t by ring,mul_assoc (t^3) t,mul_assoc (t^3) t,<-mul_add]
  exact mul_dvd_mul (dvd_refl _) (by simpa only [mul_assoc] using pn)
end
section
set_option maxHeartbeats 700000
variable {t:K[X]}
theorem uB7k {E:K[X]} (p:zCU D t E):
  ∃H,qbw t E D.f0 D.f1 H:=by
 obtain ⟨α₀,hα₀⟩:=p.l
 obtain ⟨α₂,hα₂⟩:=p.m
 obtain ⟨α₄,hα₄⟩:=p.n
 obtain ⟨α₅,hα₅⟩:=p.da
 obtain ⟨α₃,hα₃⟩:=p.db
 obtain ⟨α₁,hα₁⟩:=p.dc
 let H:BiPoly K:=C (t^4*p.A)*X^4+C (t^2*p.B)*X^2+C p.C₀
 let A:BiPoly K:=C α₀+C (t^1*α₁)*X^1+C (t^2*α₂)*X^2+C (t^3*α₃)*X^3+
  C (t^4*α₄)*X^4+C (t^5*α₅)*X^5
 let W:BiPoly K:=C p.ρ*X^1+C (p.ρ*p.y)
 refine ⟨H,?_,?_,?_,⟨p.g,A,W,?_,?_,?_,?_,?_,?_⟩⟩
 ·unfold H
  exact utF (utF (u83 (dvd_mul_right _ _)) (u83 (dvd_mul_right _ _))) (Xg0 _ _)
 ·unfold H
  exact (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (uqp _ _ (by decide)))) (by simp))
 ·simpa [H,coeff_add,coeff_C_mul_X_pow] using p.cop
 ·rw[h0,p.a,p.b,p.c]
  unfold H
  simp only[map_mul]
  ring
 ·rw[ugW.f0,p.c,p.b,p.a,sub_eq_iff_eq_add.mp hα₀,show derivative (t^2*(p.g*p.B))=t^2*(p.g*p.B).derivative by rw[derivative_mul,uc9,zero_mul,zero_add],
   show derivative (t^4*(p.g*p.A))=t^4*(p.g*p.A).derivative by rw[derivative_mul,ufG,zero_mul,zero_add]]
  rw[sub_eq_iff_eq_add.mp hα₁,sub_eq_iff_eq_add.mp hα₂,sub_eq_iff_eq_add.mp hα₃,
   sub_eq_iff_eq_add.mp hα₄,sub_eq_iff_eq_add.mp hα₅]
  unfold H W A
  simp only[map_mul,map_add,map_neg,map_pow]
  ring
 ·exact utF (utF (utF (utF (utF (Xg0 α₀ t) (uzb t 1 α₁)) (uzb t 2 α₂)) (uzb t 3 α₃)) (uzb t 4 α₄)) (uzb t 5 α₅)
 ·have plus {u v:BiPoly K}:u.natDegree<=5->v.natDegree<=5->(u+v).natDegree<=5:=fun a b=>(natDegree_add_le _ _).trans (max_le a b)
  exact plus (plus (plus (plus (plus (show (C α₀:BiPoly K).natDegree<=5 by simp) (uqp 5 (t^1*α₁) (i:=1) (by decide))) (uqp 5 (t^2*α₂) (i:=2) (by decide))) (uqp 5 (t^3*α₃) (i:=3) (by decide))) (uqp 5 (t^4*α₄) (i:=4) (by decide))) (uqp 5 (t^5*α₅) (i:=5) (by decide))
 ·apply Taper.small
  unfold W
  exact (natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (by rw[natDegree_C];decide))
 ·unfold W
  exact (natDegree_add_le _ _).trans (max_le (uqp _ _ (by decide)) (by rw[natDegree_C];decide))
theorem uB7j {E:K[X]} {F G H:BiPoly K} (h:qbw t E F G H) {u:K[X]} (ut:u∣t):qbw u E F G H:=by
 have act {q:ℕ} {A:BiPoly K} (v:Taper t A q):Taper u A q:=fun k=>(pow_dvd_pow_of_dvd ut _).trans (v k)
 obtain ⟨g,A,Z₀,hm,fm,at₀,ad,zt,zd⟩:=h.lift
 exact ⟨act h.td,h.hd,h.cop.of_isCoprime_of_dvd_left ut,⟨g,A,Z₀,hm,fm,act at₀,ad,act zt,zd⟩⟩
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open ubr.LinearJet.Pencil.Reduced.Equiv
section
theorem data {V:Finset K} (sz:6<= V.card) (t:K[X]) (tm:t.Monic)
  (d:∀z∈V,NativeAt g z (P z) (Az z))
  (ch:∀z h,Charges (d z h).D t) (A:K[X]) (am:A.Monic) (ga:∀z h,GCD t ((d z h).D.gj 0) A)
  (tight:Bool) (duo:tight=true->∀z hz,loc (sites g t)∣t->loc (sites g t)∣(d z hz).D.gj 0->
    Fixed.FB4 t (loc (sites g t)) (d z hz).D.F):
  ∃p:ueX.udl.Data g (sites g t) V P t,
   p.E.natDegree=(sites g t).card/\p.D.natDegree+p.E.natDegree<= t.natDegree/\p.tight=tight:=by
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< V.card by omega)
 obtain ⟨R,eq,rm,cop⟩:=et (d z hz) (ch z hz) (ga z hz) am V sz
 let E:=loc (sites g t)
 have em:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
 have ea:E∣A:=⟨R,eq.trans (mul_comm _ _)⟩
 have ra:R∣A:=⟨E,eq⟩
 have at₁:A∣t:=(ga z hz).1
 have ce (B:K[X]) (ba:B∣A) (y:K) (hy:y∈V):
   Mandatory.Center B (ca g.F) (cb g.F) g.F y (P y):=by
  obtain ⟨e0,e1⟩:=coords (d y hy)
  rw[<-(d y hy).message]
  exact (ch y hy).center e0 e1 (d y hy).contact.symm (ba.trans at₁) (ba.trans (ga y hy).2.1)
 have bd:R.natDegree+E.natDegree<= t.natDegree:=by
  have:=natDegree_le_of_dvd at₁ tm.ne_zero
  rwa [eq,natDegree_mul rm.ne_zero em.ne_zero] at this
 refine ⟨⟨R,E,ca g.F,cb g.F,rm,em,tm,ea.trans at₁,cop,qnO g.F q 0,qnO g.F q 1,
  ?_,ce R ra,ce E ea,?_,?_,fun i hi=>loc_factor i (sites g t) hi,?_,tight,?_,
  fun i hk hi=>qQd (d z hz) (ch z hz) i hk hi V sz⟩,?_,?_,rfl⟩
 ·intro y hy
  rw[<-(d y hy).contact]
  exact (ch y hy).shape
 ·intro y hy
  let D:=(d y hy).D
  have gd:GCD t (D.f1.eval D.P) A:=(ga y hy).dual
   ((dvd_pow_self _ (by decide:2≠0)).trans ((ch y hy).germ D.P))
  rw[<-(d y hy).message,<-(d y hy).contact,<-ubN.f1]
  change ∃L:K[X],D.f1.eval D.P=R*E*L/\IsCoprime t L
  rw[show R*E=A from eq.symm]
  exact gd.split ((ch y hy).qyp at₁ (ga y hy).2.1 _)
 ·intro y hy
  rw[<-(d y hy).message,<-(d y hy).contact,<-ubN.f1]
  exact (d y hy).D.u0K
 ·intro i hi y hy
  have h:=(zGQ (d y hy) (ch y hy) i hi V sz).1
  rw[<-(d y hy).fitSet,(d y hy).fullFits] at h
  rw[<-(d y hy).message,ubx.udz]
  exact h.trans ((d y hy).received i)
 ·intro tr y hy
  rw[<-(d y hy).contact]
  exact duo tr y hy (ea.trans at₁) (ea.trans (ga y hy).2.1)
 ·dsimp only
  exact loc_deg (sites g t)
 ·dsimp only
  exact bd
end
section
theorem batch (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1\/q=2) (win:ResidualWindow g)
  {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t)
  (td:v.t.natDegree<=6000) (large:100001000000<= V.card):
  ∃U⊆V,V.card<= U.card+504000/\
   ∀W⊆U,6<= W.card-> ∃z:ueX.udl.Data g (sites g (normalize v.t)) W P (normalize v.t),
   z.E.natDegree=(sites g (normalize v.t)).card/\z.D.natDegree+z.E.natDegree<=(normalize v.t).natDegree/\
    (p.r₀.derivative=0->p.r₁.derivative=0->z.tight=true):=by
 let t:=normalize v.t
 have tm:t.Monic:=monic_normalize v.tn
 have tn:t.natDegree<=6000:=by rwa [show t=normalize v.t from rfl,natDegree_normalize]
 have subS:V⊆S:=fun z h=>(u.good z (sub h)).mem
 obtain ⟨U,us,b,A,am,gc⟩:=cohort x hq win subS t tm.ne_zero (by omega)
 refine ⟨U,us,by omega,?_⟩
 intro W ws sz
 let tight:=decide (p.r₀.derivative=0/\p.r₁.derivative=0)
 have gd (z:K) (hz:z∈W):GCD t ((x.d z (subS (us (ws hz)))).D.gj 0) A:=by
  rw[<-x.c z (subS (us (ws hz)))]
  exact gc z (ws hz)
 have duo (tr:tight=true) (y:K) (hy:y∈W)
   (th:loc (sites g t)∣t) (ec:loc (sites g t)∣(x.d y (subS (us (ws hy)))).D.gj 0):
   Fixed.FB4 t (loc (sites g t)) (x.d y (subS (us (ws hy)))).D.F:=by
  obtain ⟨d₀,d₁⟩:=of_decide_eq_true tr
  have dt:=(normalize_associated v.t).dvd
  have e:=th.trans dt
  have ht:=us (ws hy)
  obtain ⟨N,ln⟩:=u.uB7h x (sub ht) hq (rt y ht) sub rt (by omega) e ec d₀ d₁
  have c:=(charges u x hq (sub ht) (rt y ht)).simple
  have sp:∀a:L₀,zmap a v.t=0->zmap a ((x.d y (subS ht)).D.gj 0)=0->
    zmap a ((x.d y (subS ht)).D.gj 0).derivative≠0:=by
   intro a ha
   exact c a (wtu ha (normalize_associated v.t).symm.dvd)
  obtain ⟨r⟩:=uB7l v.tn N ln e sp
  obtain ⟨H,jh⟩:=uB7k r
  rw[ubN.f0,ubN.f1] at jh
  exact ⟨H,uB7j jh dt⟩
 obtain ⟨z,a,b,zt⟩:=data sz t tm (fun y h=>x.d y (subS (us (ws h))))
  (fun z hz=>charges u x hq (sub (us (ws hz))) (rt z (us (ws hz)))) A am gd tight duo
 exact ⟨z,a,b,fun h k=>zt.trans (decide_eq_true ⟨h,k⟩)⟩
end
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
section
open ubr.LinearJet.Pencil.Reduced.Equiv ubr.S47
structure Shift (D R:ubN) (r t c b J j:K[X]):Prop where
 rn:r≠0
 dr:r.derivative=0
 tn:t≠0
 cn:c≠0
 rt:IsCoprime r t
 rc:IsCoprime r c
 rJ:IsCoprime r J
 rz:IsCoprime r R.ResY
 ra:IsCoprime r (R.gj 2)
 ct:ChartNative47 D
 h: ∀W:K[X],J*weI D (W+b) c=j*weI R W (r*t)
 f: ∀W:K[X],J*(r*t*c)*wnC D (W+b) c=j*(r*t*c)*wnC R W (r*t)+
   j*weI R W (r*t)*(u7F (r*t) b c).eval W
namespace Shift
variable {R:ubN} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
def eps (t c b:K[X]) (Y₁:K[X][X]):=
 C (t.derivative*c-t*c.derivative)*Y₁-C (t*(b.derivative*c+b*c.derivative))
def hstar (R:ubN) (t:K[X]) (B:K[X][X]):=(sc R.f1 t 4).comp B
def fstar (R:ubN) (t:K[X]) (B:K[X][X]):=(sc R.f0 t 5).comp B
theorem hscale (D:ubN) (r B t:K[X]):
  weI D (r*B) (r*t)=r^4*weI D B t:=by unfold weI;ring
theorem fscale (D:ubN) (r B t:K[X]):
  wnC D (r*B) (r*t)=r^5*wnC D B t:=by unfold wnC;ring
theorem zpn (R:ubN) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]):
  (hstar R t B).eval x=weI R (B.eval x) t:=by rw[hstar,eval_comp,hval _ tn]
theorem zSt (R:ubN) {t:K[X]} (tn:t≠0) (B:K[X][X]) (x:K[X]):
  (fstar R t B).eval x=wnC R (B.eval x) t:=by rw[fstar,eval_comp,fval _ tn]
include s
theorem herr (w:K[X]):J*c^4*D.f1.eval w=j*weI R (c*w-b) (r*t):=by
 have E:=s.h (c*w-b)
 rw[sub_add_cancel,show weI D (c*w) c=c^4*D.f1.eval w by
  rw[<-xqW,<-hscale,mul_one],<-mul_assoc] at E
 exact E
theorem ferr (w:K[X]):
  J*t*c^6*D.f0.eval w=j*(t*c*wnC R (c*w-b) (r*t)+weI R (c*w-b) (r*t)*
  ((t.derivative*c-t*c.derivative)*(c*w-b)-t*(b.derivative*c+b*c.derivative))):=by
 have E:=s.f (c*w-b)
 rw[sub_add_cancel,show wnC D (c*w) c=c^5*D.f0.eval w by
  rw[<-jZJ,<-fscale,mul_one]] at E
 have et (W:K[X]):(u7F (r*t) b c).eval W=r*((t.derivative*c-t*c.derivative)*W-
   t*(b.derivative*c+b*c.derivative)):=by
  simp only[u7F,eval_add,eval_sub,eval_mul,eval_C,eval_X,derivative_mul,s.dr]
  ring
 rw[et] at E
 apply mul_left_cancel₀ s.rn
 linear_combination E
theorem hbase:C (J*c^4)*D.f1=C j*hstar R (r*t) (C c*X-C b):=by
 apply Polynomial.funext
 intro W
 rw[eval_mul,eval_C,eval_mul,eval_C,zpn _ (mul_ne_zero s.rn s.tn),eval_sub,
  eval_mul,eval_C,eval_X,eval_C,s.herr]
theorem fbase:C (J*t*c^6)*D.f0=C j*(C (t*c)*fstar R (r*t) (C c*X-C b)+
  hstar R (r*t) (C c*X-C b)*eps t c b (C c*X-C b)):=by
 apply Polynomial.funext
 intro W
 simp only[eps,eval_mul,eval_C,eval_add,eval_sub,eval_X,
  zpn _ (mul_ne_zero s.rn s.tn),zSt _ (mul_ne_zero s.rn s.tn)]
 exact s.ferr W
end Shift
end
namespace Shift
variable {R:ubN} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
section
include s
theorem jcop:IsCoprime r j:=by
 apply (zcop _ _).mpr
 intro x
 by_contra! h
 have u {V:K[X]} (a:IsCoprime r V):=((zcop _ _).mp a x).resolve_left (not_not.mpr h.1)
 have he:=congrArg (fun p:K[X][X]=>p.map (zmap x)) s.hbase
 have fe:=congrArg (fun p:K[X][X]=>p.map (zmap x)) s.fbase
 have uz {L:K[X]} (n:IsCoprime r L):(C (zmap x L):L₀[X])≠0:=C_ne_zero.mpr (u n)
 simp only[Polynomial.map_mul,map_C,h.2,C_0,zero_mul] at fe he
 exact (ugW.zWS s.ct x).elim
  (fun p=>p ((mul_eq_zero.mp fe).resolve_left (uz ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right))))
  (fun p=>p ((mul_eq_zero.mp he).resolve_left (uz (s.rJ.mul_right s.rc.pow_right))))
theorem xct: ∃μ V:K[X],c*μ-b=r*V:=by
 obtain ⟨a,k,h⟩:=s.rc
 exact ⟨k*b,-a*b,by linear_combination b*h⟩
theorem jjX: ∃L W:K[X],-(b.derivative*c+b*c.derivative)-c^2*L=r*W:=by
 obtain ⟨a,k,h⟩:=show IsCoprime r (c^2) from s.rc.pow_right
 let e:=b.derivative*c+b*c.derivative
 refine ⟨-k*e,-a*e,?_⟩
 change -e-c^2*(-k*e)=r*(-a*e)
 linear_combination e*h
end
section
include s
theorem xXn {μ V:K[X]} (vm:c*μ-b=r*V):
  C (J*c^4)*pull μ r D.f1=C (r^4)*(C j*hstar R t (C c*X+C V)):=by
 apply Polynomial.funext
 intro W
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval]
 rw[s.herr,zpn _ s.tn,eval_add,eval_mul,eval_C,eval_X,eval_C,
  show c*(r*W+μ)-b=r*(c*W+V) by linear_combination vm,hscale]
 ring
theorem jEF {μ V L M:K[X]} (vm:c*μ-b=r*V)
  (lm:-(b.derivative*c+b*c.derivative)-c^2*L=r*M):
  C (J*t*c^6)*(pull μ r D.f0-C L*pull μ r D.f1)=
  C (r^5)*(C j*(C (t*c)*fstar R t (C c*X+C V)+
  hstar R t (C c*X+C V)*(C (t.derivative*c-t*c.derivative)*(C c*X+C V)+C (t*M)))):=by
 apply Polynomial.funext
 intro W
 let B:=c*W+V
 let Y₁:=r*W+μ
 have E:c*Y₁-b=r*B:=by unfold Y₁ B;linear_combination vm
 have fe:=s.ferr Y₁
 have he:=s.herr Y₁
 rw[E,hscale,fscale] at fe
 rw[E,hscale] at he
 have ce:(t.derivative*c-t*c.derivative)*(r*B)-t*(b.derivative*c+b*c.derivative)=
   r*((t.derivative*c-t*c.derivative)*B+t*M)+t*c^2*L:=by linear_combination t*lm
 rw[ce] at fe
 simp only[pull,eval_mul,eval_C,eval_X,eval_add,eval_comp,taylor_eval,
  zpn _ s.tn,zSt _ s.tn,eval_sub]
 change J*t*c^6*(D.f0.eval Y₁-L*D.f1.eval Y₁)=
   r^5*(j*(t*c*wnC R B t+weI R B t*((t.derivative*c-t*c.derivative)*B+t*M)))
 linear_combination fe-(L*t*c^2)*he
end
section
include s
theorem carry {μ V:K[X]} (vm:c*μ-b=r*V):
  ∃H K₀ L:K[X][X],pull μ r D.f1=C r^4*H/\pull μ r D.f0=C r^4*(C r*K₀+H*L):=by
 obtain ⟨A,M,lm⟩:=s.jjX
 have req (l:ℕ) (u:K[X]) (cp:IsCoprime r u) (P Q:K[X][X])
   (eq:C u*P=C (r^l)*Q):C r^l∣P:=
  ((cp.map C).pow_left).dvd_of_dvd_mul_left (by rw[eq,map_pow];exact dvd_mul_right _ _)
 obtain ⟨H,he⟩:=req 4 _ (s.rJ.mul_right s.rc.pow_right) _ _ (s.xXn vm)
 obtain ⟨K₀,ke⟩:=req 5 _ ((s.rJ.mul_right s.rt).mul_right s.rc.pow_right)
  _ _ (s.jEF vm lm)
 refine ⟨H,K₀,C A,he,?_⟩
 rw[he] at ke
 linear_combination ke
theorem leading {μ:K[X]} {H:K[X][X]} (he:pull μ r D.f1=C r^4*H):
  H.natDegree=4/\H.leadingCoeff=D.gj 2:=by
 have nd:(C r*(X:K[X][X])).natDegree=1:=natDegree_C_mul_X _ s.rn
 have hd:(pull μ r D.f1).natDegree=4:=by
  rw[pull,natDegree_comp,nd,natDegree_taylor,D.uhq,mul_one]
 have rn:C r^4≠(0:K[X][X]):=pow_ne_zero _ (C_ne_zero.mpr s.rn)
 have hn:H≠0:=by
  intro h
  rw[he,h,mul_zero,natDegree_zero] at hd
  contradiction
 have lt:=congrArg (@Polynomial.leadingCoeff K[X] _) he
 rw[pull,leadingCoeff_comp (show (C r*(X:K[X][X])).natDegree≠0 by rw[nd];decide),leadingCoeff_C_mul_X,
  leadingCoeff_taylor,natDegree_taylor,D.uhq,leadingCoeff_mul,
  leadingCoeff_pow,leadingCoeff_C] at lt
 rw[he,natDegree_mul rn hn,<-map_pow,natDegree_C,zero_add] at hd
 refine ⟨hd,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 4 s.rn)
 have cc:D.f1.leadingCoeff=D.gj 2:=by
  unfold Polynomial.leadingCoeff
  rw[D.uhq]
  exact D.ukh 2
 rw[<-lt,cc,mul_comm]
set_option maxHeartbeats 90000 in
theorem frame {A μ V:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime r (D.gj 2))
  (flat:(D.gj 2*A).derivative=0):
  Nonempty (ub7.Frame r A μ D.F):=by
 obtain ⟨H,K₀,L,he,fe⟩:=s.carry vm
 obtain ⟨hd,hl⟩:=s.leading he
 have e1:D.F.coeff 1=D.f1:=by rw[ubN.f1]
 have e0:D.F.coeff 0=D.f0:=by rw[ubN.f0]
 have a:(D.F.coeff 1).coeff 4=D.gj 2:=by rw[e1];exact D.ukh 2
 refine ⟨⟨H,K₀,L,s.rn,s.dr,by rw[e1];exact D.uhq.le,
  by rw[e0];exact D.uj0,by rw[a];exact cp,by rw[a];exact flat,?_,by rw[hl];exact cp.symm,
  hd,?_,?_⟩⟩
 ·rw[a,e0,ulj]
  exact D.uqE 2
 ·rw[e1]
  exact he
 ·rw[e0]
  exact fe
end
end Shift
section
open ubr.S47
theorem qQH (R:ubN) {N T:K[X]} (x:L₀)
  (an:zmap x (R.gj 2)≠0) (rn:zmap x R.ResY≠0)
  (nt:zmap x N≠0\/zmap x T≠0) (ct:liftC R N T=0):
  zmap x (weI R N T)≠0:=by
 intro zero
 by_cases tx:zmap x T=0
 ·have ne:=nt.resolve_right (not_not.mpr tx)
  apply mul_ne_zero an (pow_ne_zero 4 ne)
  simpa [weI,tx] using zero
 have t0:T≠0:=fun e=>tx (by rw[e,map_zero])
 have fz:zmap x (wnC R N T)=0:=by
  unfold liftC at ct
  have e:=congrArg (zmap x) ct
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left tx
 rw[<-fval _ t0,<-eval_map_apply] at fz
 rw[<-hval _ t0,<-eval_map_apply] at zero
 have fd:(sc R.f0 T 5).natDegree<=5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.uj0
 have hd:(sc R.f1 T 4).natDegree<=4:=by
  rw[hsc,natDegree_scaleRoots,R.uhq]
 have e:=uoN.u7K
  (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
 rw[resultant_map_map] at e
 have h:=scaled R T 0
 rw[taylor_zero,taylor_zero] at h
 rw[h,map_mul,map_pow] at e
 exact mul_ne_zero (pow_ne_zero 20 tx) rn e
end
namespace Shift
variable {R:ubN} {r t c b J j:K[X]} (s:Shift D R r t c b J j)
include s
omit s in
theorem cscale (R:ubN) (d n t:K[X]):
  liftC R (d*n) (d*t)=d^6*liftC R n t:=by
 rw[liftC,liftC,hscale,fscale,derivative_mul,derivative_mul]
 linear_combination d^5*n*t*weI R n t*d.derivative*(CharTwo.two_eq_zero (R:=K[X]))
theorem hpass {N T:K[X]} (nt:IsCoprime N T) (ct:liftC R N (T*t)=0):
  IsCoprime r (weI R N (T*t)):=by
 apply (zcop _ _).mpr
 intro x
 by_cases h:zmap x r=0
 ·have u {V:K[X]} (a:IsCoprime r V):=((zcop _ _).mp a x).resolve_left (not_not.mpr h)
  refine Or.inr (qQH R x (u s.ra) (u s.rz) ?_ ct)
  refine ((zcop _ _).mp nt x).imp_right ?_
  intro z
  rw[map_mul]
  exact mul_ne_zero z (u s.rt)
 exact Or.inl h
theorem journey {μ V n e d:K[X]} (vm:c*μ-b=r*V) (cp:IsCoprime n e)
  (re:r=d*e) (de:c*D.P-b=d*n) (ce:liftC R (c*D.P-b) (r*t)=0):
  d∣D.P-μ/\∃h:K[X],IsCoprime r h/\D.f1.eval D.P=d^4*h:=by
 have dn:d≠0:=left_ne_zero_of_mul (show d*e≠0 by rw[<-re];exact s.rn)
 have strip {P:K[X]} (cq:IsCoprime r P):IsCoprime d P:=by rw[re] at cq;exact cq.of_mul_left_left
 have cop:=strip s.rc
 refine ⟨cop.dvd_of_dvd_mul_left ?_,?_⟩
 ·exact ⟨n-e*V,by linear_combination de-vm-V*re⟩
 rw[de,re,mul_assoc,cscale] at ce
 have cn:liftC R n (e*t)=0:=(mul_eq_zero.mp ce).resolve_left (pow_ne_zero _ dn)
 have E:=s.herr D.P
 rw[de,re,mul_assoc d e t,hscale] at E
 have dp:IsCoprime (d^4) (J*c^4):=strip (s.rJ.mul_right s.rc.pow_right) |>.pow_left
 obtain ⟨h,hh⟩:=dp.dvd_of_dvd_mul_left (by rw[E,mul_left_comm];exact dvd_mul_right _ _)
 rw[hh,mul_left_comm,mul_left_comm j] at E
 have val:=mul_left_cancel₀ (pow_ne_zero 4 dn) E
 have uv:=s.jcop.mul_right (s.hpass cp cn)
 rw[<-val] at uv
 exact ⟨h,uv.of_mul_right_right,hh⟩
end Shift
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthNatPass48
section UnitBlockDarbouxReflectSky51
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
section
include N in
theorem uDFt (a b:K[X]) (y:RatK) (eq:φ a=φ b*y):
  (φ b)^2*d.d1 y=φ (a.derivative*b+a*b.derivative)/\
  (φ b)^3*d.d2 y=φ (hasseDeriv 2 a*b^2+a.derivative*b*b.derivative +
    a*b.derivative^2+a*b*hasseDeriv 2 b):=by
 have d1:=congrArg d.d1 eq
 have d2:=congrArg d.d2 eq
 rw[d.m1,N.map1,N.map1,hasseDeriv_one] at d1
 rw[d.m2,N.map2,N.map2,N.map1,hasseDeriv_one] at d2
 simp only[map_add,map_mul,map_pow,eq]
 constructor
 ·linear_combination -φ b*d1-(φ b*y*φ b.derivative)*CharTwo.two_eq_zero (R:=RatK)
 ·linear_combination -(φ b)^2*d2+φ b*φ b.derivative*d1-
   ((φ b)^2*y*φ (hasseDeriv 2 b)+φ b*φ a.derivative*φ b.derivative)*
    CharTwo.two_eq_zero (R:=RatK)
theorem qiK (D:ubN) (a b:K[X]) (y:RatK) (eq:φ a=φ b*y):
  φ (weI D a b)=φ b^4*E(y) D.f1/\φ (wnC D a b)=φ b^5*E(y) D.f0:=by
 rw[uAih,u7q,quartic_dx]
 simp only[ucH.quartic,weI,wnC,map_add,map_mul,map_pow,evC,evX,eq]
 constructor<;>ring
include N in
theorem uCN2 (D:ubN) {a b:K[X]} (bn:b≠0) (y:RatK)
  (eq:φ a=φ b*y) (z:liftC D a b=0):
  E(y) D.f0=E(y) D.f1*d.d1 y:=by
 obtain ⟨eh,ef⟩:=qiK D a b y eq
 have hn:φ b≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr bn
 apply mul_left_cancel₀ (pow_ne_zero 6 hn)
 have f:=congrArg φ z
 rw[liftC,map_add,map_mul,map_mul,eh,ef,<-(uDFt N a b y eq).1,map_zero] at f
 linear_combination f-(φ b^6*E(y) D.f1*d.d1 y)*CharTwo.two_eq_zero (R:=RatK)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem Xgj {y:K} (hy:y∈u.V):φ (u.numer y)=φ (u.denom y)*u.wes y:=by
 have hn:φ (u.denom y)≠0:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr (u.dn hy)
 rw[wes,mul_div_cancel₀ _ hn]
include N in
theorem zTt (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  E(u.wes y) D.f0=E(u.wes y) D.f1*d.d1 (u.wes y):=by
 have e:=u.wvz x hy
 rw[x.cform p u.z u.hz.mem] at e
 exact uCN2 N _ (u.dn hy) (u.wes y) (u.Xgj hy) e
end LinearJet.Pencil.Reduced.Equiv
end
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ucD ube ubw N47 ucZ ucK ucb
open ubr ugW ub7
namespace udl
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open ubr.S47
theorem uBlj (R:ubN) {N T:K[X]} (x:L₀)
  (tx:zmap x T≠0) (rn:zmap x R.ResY≠0)
  (ct:liftC R N T=0):
  zmap x (weI R N T)≠0:=by
 intro zero
 have t0:T≠0:=fun e=>tx (by rw[e,map_zero])
 have fz:zmap x (wnC R N T)=0:=by
  unfold liftC at ct
  have e:=congrArg (zmap x) ct
  rw[map_add,map_mul,map_mul,zero,mul_zero,add_zero,map_zero] at e
  exact (mul_eq_zero.mp e).resolve_left tx
 rw[<-fval _ t0,<-eval_map_apply] at fz
 rw[<-hval _ t0,<-eval_map_apply] at zero
 have fd:(sc R.f0 T 5).natDegree<=5:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_C,zero_add,natDegree_scaleRoots]
  exact R.uj0
 have hd:(sc R.f1 T 4).natDegree<=4:=by
  rw[hsc,natDegree_scaleRoots,R.uhq]
 have e:=uoN.u7K
  (natDegree_map_le.trans fd) (natDegree_map_le.trans hd) (by decide) fz zero
 rw[resultant_map_map] at e
 have h:=scaled R T 0
 rw[taylor_zero,taylor_zero] at h
 rw[h,map_mul,map_pow] at e
 exact mul_ne_zero (pow_ne_zero 20 tx) rn e
end
end udl
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
section
open Polynomial ubi ucn ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
attribute [local irreducible] Ndom
open ubQ.ub2.ugW (zcop zmap zapply)
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace udI
noncomputable section
variable (a:udI D U P S r t u g ix loss)
section
def unJ (D:ubN) (r t:K[X]):=
  (Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset).filter (zDp r t)
theorem uAbF (σ:L≃ₐ[K]L) (v:L) (p:K[X]):
  zmap (σ v) p=σ (zmap v p):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
  | monomial n a=>
   simp only[zapply,Polynomial.map_monomial,eval_monomial,map_mul,map_pow]
   rw[show σ (ι a)=ι a from σ.commutes _]
theorem uDgr (D:ubN) (r t:K[X]) (σ:L≃ₐ[K]L) (v:L)
  (hv:v∈unJ D r t):σ v∈unJ D r t:=by
  obtain ⟨e,hr,ht⟩:=Finset.mem_filter.mp hv
  refine Finset.mem_filter.mpr ⟨?_,?_,?_⟩
  ·apply Finset.mem_union.mpr
   rcases Finset.mem_union.mp e with k|k
   ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp k
    exact Or.inl (Finset.mem_image.mpr ⟨i,hi,(σ.commutes _).symm⟩)
   ·right
    rw[Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,<-zapply] at k ⊢
    rw[uAbF,k,map_zero]
  ·rw[uAbF]
   exact (_root_.map_ne_zero _).mpr hr
  ·rw[uAbF]
   exact (_root_.map_ne_zero _).mpr ht
theorem uApL {p:K[X]} (c:IsCoprime p Ndom) (i:I):zmap (x i) p≠0:=by
  change (p.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
  rw[eval_map_apply]
  exact (_root_.map_ne_zero _).mpr (usH c i)
include a in
theorem uBOc (clean:∀j∈U,IsCoprime (S j) D.ResY)
  {v:L} (hv:v∈unJ D r t) (j:K) (hj:j∈U):zmap v (S j*t)≠0:=by
  obtain ⟨e,_,ht⟩:=Finset.mem_filter.mp hv
  rw[map_mul]
  refine mul_ne_zero ?_ ht
  rcases Finset.mem_union.mp e with k|k
  ·obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp k
   exact uApL (a.base _ hj).2.2.1 i
  ·rw[Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,<-zapply] at k
   exact ((zcop _ _).mp (clean j hj) v).resolve_right (not_not.mpr k)
end
section
theorem Ground.uBOa {M:Finset L} (d:Ground M U D P S r t u g):
  unJ D r t⊆M:=by
  intro i hi
  exact (Finset.union_subset d.grid d.cash) (Finset.mem_filter.mp hi).1
include a
theorem uBOd:
  (∑v∈unJ D r t,rootMultiplicity v (uho D))+
    (20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree)<= D.ResY.natDegree:=by
  obtain ⟨M,d⟩:=(ground:∃M,Ground M U D P S r t u g)
  have s:=d.uBOa
  have e:uho D=D.ResY.map ι:=by
   unfold uho h f
   rw[resultant_map_map]
   rfl
  rw[<-d.spend,<-show M.filter (·∈unJ D r t)=unJ D r t by
    ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
    Finset.sum_filter,<-Finset.sum_add_distrib]
  apply le_trans _ (zwZ M D.ResY)
  apply Finset.sum_le_sum
  intro v _
  split
  ·next hv=>
   rw[(a.empty v (Finset.mem_filter.mp hv).2).1,add_zero,e]
   exact le_rfl
  ·rw[zero_add]
   by_cases op:zDp r t v
   ·rw[(a.empty v op).1];exact Nat.zero_le _
   ·have h:=(a.covered v op).1
    rw[e] at h;exact h
theorem uBOb {j:K} (hj:j∈U):
  (∑v∈unJ D r t,ord v (hval D P S t j))+
    (4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree)=(hval D P S t j).natDegree:=by
  obtain ⟨M,d⟩:=(ground:∃M,Ground M U D P S r t u g)
  have s:=d.uBOa
  rw[<-d.debit,<-d.hdeg j hj,<-show M.filter (·∈unJ D r t)=unJ D r t by
    ext v;exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h=>s h)),
    Finset.sum_filter,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split
  ·next hv=>rw[(a.empty v (Finset.mem_filter.mp hv).2).2.1,add_zero]
  ·next hv=>
   rw[zero_add]
   by_cases op:zDp r t v
   ·rw[(a.empty v op).2.1]
    symm
    by_cases ex:zmap v (S j*t)=0
    ·exact a.pole v op.2 j hj ex
    ·have re:zmap v D.ResY≠0:=by
      intro e
      apply hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr ?_),op⟩
      rw[Multiset.mem_toFinset,mem_roots (mapped D.ResY_ne_zero),IsRoot,<-zapply]
      exact e
     exact ws2 (udl.uBlj D v ex re (a.graph j hj).1)
   ·exact ((a.covered v op).2 j hj).symm
end
section
open ugI
open ucH.uco.Grove
theorem uDgn (s:ubh D) (r t:K[X]):
  (∑v∈unJ D r t,u1j s v)+503*D.n0+439*D.n1 <=
    1755*2097152+788*D.n3+101*(off s).card:=by
  let M:=Finset.univ.image x ∪ (D.ResY.map ι).roots.toFinset
  have e:unJ D r t⊆M:=Finset.filter_subset _ _
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Finset.sum_le_sum_of_subset e) _) _).trans
  rw[wu5 M Finset.subset_union_left]
  have p0 (v:L) (hv:v∈away M):u1j s v=0:=by
   have no:¬∃i:I,x i=v:=by
    rintro ⟨i,rfl⟩
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
   unfold u1j;split
   ·contradiction
   ·rfl
  rw[Finset.sum_eq_zero p0,add_zero]
  have p (i:I):u1j s (x i)+503*zero D i+439*one D i<=1755+788*three D i+101*flag (i∈off s):=by
   rw[uAp8]
   unfold zvq zero one three flag
   split_ifs<;>omega
  have c:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>p i
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,qK8,qRQ,qOl,zwr,
   Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
   Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at c
  exact c
include a in
theorem u8u {j:K} (hj:j∈U) {i:I}
  (hi:i∈uff D (P j) (S j*t) t):
  x i∈unJ D r t/\zhg D (P j) (S j*t) (x i)=true:=by
  obtain ⟨_,ht,e⟩:=Finset.mem_filter.mp hi
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_union.mpr
   (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))),uApL a.rc i,?_⟩,?_⟩
  ·change (t.map ι).eval (ι (BinaryIRSProfile.domain i))≠0
   rw[eval_map_apply]
   exact (_root_.map_ne_zero _).mpr ht
  ·rw[qyh]
   exact decide_eq_true e
include a in
theorem uDgq {j:K} (hj:j∈U):
  (uff D (P j) (S j*t) t).card<=(∑v∈unJ D r t,(if zhg D (P j) (S j*t) v then 1 else 0)):=by
  let F:=uff D (P j) (S j*t) t
  have e:F.image x⊆unJ D r t:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
   exact (a.u8u hj hi).1
  apply le_trans _ (Finset.sum_le_sum_of_subset e)
  rw[Finset.sum_image wfr.injOn]
  refine le_of_eq ?_
  have p (i:I) (hi:i∈F):(if zhg D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
   if_pos (a.u8u hj hi).2
  exact ((Finset.sum_congr rfl p).trans (by simp[F])).symm
include a in
theorem uDgp {j:K} (hj:j∈U):
  1479061<=(∑v∈unJ D r t,(if zhg D (P j) (S j*t) v then 1 else 0))+loss:=by
  apply (a.many j hj).trans
  apply Nat.add_le_add_right
  let F:=uff D (P j) (S j*t) t
  have e:F.image x⊆unJ D r t:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
   exact (a.u8u hj hi).1
  apply le_trans _ (Finset.sum_le_sum_of_subset e)
  rw[Finset.sum_image wfr.injOn]
  refine le_of_eq ?_
  have p (i:I) (hi:i∈F):(if zhg D (P j) (S j*t) (x i) then 1 else 0:ℕ)=1:=
   if_pos (a.u8u hj hi).2
  exact ((Finset.sum_congr rfl p).trans (by simp[F])).symm
end
section
open ugI
open ucH.uco.Grove
include a in
theorem uDgs {j:K} (hj:j∈U) {B:ℕ}
  (work:∀v∈unJ D r t,XeS D (P j) (S j*t) B v):
  let V:=unJ D r t
  let R:=∑v∈V,r51 D (P j) (S j*t) v
  let T:=∑v∈V,usW D (P j) (S j*t) B v
  T<=2*R/\R+2*1479061<= T+2*(loss+D.n0+D.n1):=by
  intro V R T
  let A:=r51 D (P j) (S j*t)
  let M:=usW D (P j) (S j*t) B
  let F:=uff D (P j) (S j*t) t
  have p (v:L) (hv:v∈V):A v<= M v/\M v<=2*A v:=by
   obtain ⟨x,y,_⟩:=work v hv
   exact ⟨by unfold A M;omega,y⟩
  constructor
  ·unfold R T
   rw[Finset.mul_sum]
   exact Finset.sum_le_sum fun v hv=>(p v hv).2
  have e:((F\low D).image x)⊆V:=by
   intro z hz
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
   exact (a.u8u hj (Finset.mem_sdiff.mp hi).1).1
  have xh (i:I) (hi:i∈F\low D):2<= M (x i)-A (x i):=by
   obtain ⟨hit,n⟩:=Finset.mem_sdiff.mp hi
   have k:2<= D.k i:=by
    by_contra! h
    exact n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   obtain ⟨xo,xe⟩:=a.u8u hj hit
   obtain ⟨l,_,g⟩:=work _ xo
   have:=g i rfl k xe
   unfold A M
   omega
  have gain:2*(F\low D).card<=∑v∈V,(M v-A v):=by
   apply le_trans _ (Finset.sum_le_sum_of_subset e)
   rw[Finset.sum_image wfr.injOn]
   have h:=Finset.sum_le_sum xh
   rw[Finset.sum_const,smul_eq_mul,mul_comm] at h
   exact h
  have total:R+(∑v∈V,(M v-A v))=T:=by
   change (∑v∈V,A v)+(∑v∈V,(M v-A v))=∑v∈V,M v
   rw[<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun v hv=>Nat.add_sub_of_le (p v hv).1
  have co:=a.many j hj
  have l:F.card<=(F\low D).card+(low D).card:=Finset.card_le_card_sdiff_add_card
  rw[low_card] at l
  change 1479061<= F.card+loss at co
  omega
end
end
end udI
end
section
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 ubQ.ub2 ubQ.ub2.ubr
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation (priority:=high) "X" =>Polynomial.X
noncomputable section
variable {D:ubN}
open Jet49
open ucH.uco.Grove ucH.uco.ufD
local notation "φ" =>algebraMap K[X] (FractionRing K[X])
local notation "ψ" =>algebraMap L[X] (FractionRing L[X])
open ubQ ucH FifthJet ucH.uco
open Twin.Cool.Link.Root
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable (a:udI D U P S r t u g ix loss)
theorem uDjI (D:ubN) (P Q:K[X]) (B:ℕ) (W:Finset L) (plan:Bool):
  (∑v∈W,utK D P Q B v plan)=
   (if plan then 21 else 20)*(∑v∈W,if zhg D P Q v then 1 else 0)+
   (if plan then 6 else 8)*(∑v∈W,r51 D P Q v)+
    (if plan then (∑v∈W,usW D P Q B v) else 0):=by
  cases plan
  ·simp only[utK,Grove.earned,Bool.false_eq_true,ite_false,add_zero,Finset.mul_sum,
    <-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro v _
   split<;> simp
  ·simp only[utK,Grove.earned,ite_true,Finset.mul_sum,<-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro v _
   split<;> simp
def xpo (D:ubN) (U:Finset K) (P S:K-> K[X]) (r t u g:K[X])
  (loss:ℕ) (F:Bool-> u9q) (dL:Hasse EL) (y:K-> EK) (T:K->ℕ):=
  ∀j∈U,∃A R:ℕ,1479061<= A+loss/\(uff D (P j) (S j*t) t).card<=A/\
   R+(4*r.natDegree+u.natDegree+4*t.natDegree+g.natDegree) =
      (weI D (P j) (S j*t)).natDegree/\
   T j<=2*R/\R+2*1479061<= T j+2*(loss+D.n0+D.n1)/\
   ∀plan:Bool,(F plan).provided D.f1 D.f0 (r*t) dL (y j)
      ((if plan then 21 else 20)*A+(if plan then 6 else 8)*R+(if plan then T j else 0)) (T j)
include a N NL in
theorem uAuy (ct:ChartNative47 D) (s:ubh D) (k:∀i,D.k i<=3)
  (clean:∀j∈U,IsCoprime (S j) D.ResY)
  (y:K-> EK) (eq:∀j∈U,φ (P j)=φ (S j*t)*y j)
  (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
  ∃ (F:Bool-> u9q) (T:K->ℕ),
   29*(F false).cost+21*(F true).cost+50*(503*D.n0+439*D.n1)+
      50*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree) <=
    50*(1755*2097152+788*D.n3+101*(off s).card+64*D.ResY.natDegree)/\
    xpo D U P S r t u g loss F dL y T:=by
  let W:=udI.unJ D r t
  let Q:=fun j=>S j*t
  let B:=U.sup (fun j=>(weI D (P j) (Q j)).natDegree)
  have cap (v:L) (_:v∈W) (j:K) (hj:j∈U):r51 D (P j) (Q j) v<= B:=by
   have p:=udI.zwZ {v} (weI D (P j) (Q j))
   rw[Finset.sum_singleton] at p
   exact p.trans (Finset.le_sup (f:=fun i=>(weI D (P i) (Q i)).natDegree) hj)
  have ev (j:K) (hj:j∈U):φ (P j)/φ (Q j)=y j:=by
   have bn:φ (Q j)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] EK)).mpr (a.qn hj)
   rw[eq j hj]
   exact mul_div_cancel_left₀ _ bn
  obtain ⟨F,cost,work,paid⟩:=fill NL N ct s k B U P Q (r*t) W
   (udI.uDgr D r t) (fun v hv=>by
    obtain ⟨v₁,v₂⟩:=(Finset.mem_filter.mp hv).2
    rw[Polynomial.map_mul,eval_mul]
    exact mul_ne_zero v₁ v₂)
   (fun _ hv j hj=>a.uBOc clean hv j hj) a.graph cap
   (fun j hj=>by rw[ev j hj];exact dy j hj) (Scene.load NL)
  refine ⟨F,(fun j=>∑v∈W,usW D (P j) (Q j) B v),?_,?_⟩
  ·rw[Finset.sum_add_distrib,<-Finset.mul_sum] at cost
   have b:=udI.uDgn s r t
   have p:=a.uBOd
   unfold W at cost
   omega
  intro j hj
  have b:=a.uDgs hj (work j hj)
  refine ⟨_,_,a.uDgp hj,a.uDgq hj,a.uBOb hj,b.1,b.2,?_⟩
  intro plan
  have p:=paid j hj plan
  rw[ev j hj,uDjI] at p
  exact p
end ugI
namespace ug1
variable {W T:ℕ}
theorem uBV0 (s:At D W T) (j:ℕ):(bot D W T j).derivative=0:=by
  unfold bot
  by_cases n:(f D).coeff (2*j)=0
  ·rw[n,reflect_zero,map_zero]
  have b:=s.2.2 j n
  have e:=s.1
  apply mul_left_cancel₀ (X_ne_zero (R:=L))
  rw[mul_zero,flip _ _ 0 (by rw[mul_assoc] at b ⊢;omega) (by omega),(native D j).2.1]
  simp
theorem uBA9 (ct:ChartNative47 D) (s:At D W T):
  Plane51 (curve D W T).h (curve D W T).f:=by
  constructor
  ·apply ucH.uco.ug1.evenFlat
   intro i hi
   rw[show i=2*(i/2)+1 by omega,zGG]
  ·apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
   rw[coeff_dXBi,coeff_zero]
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   ·rw[<-two_mul] at e
    rw[e,(zt4 ct k).1,uBV0 s]
   ·rw[e,(zt4 ct k).2]
    ext i
    rw[coeff_derivative,coeff_derivative,coeff_zero,<-Nat.cast_succ,<-Nat.cast_succ]
    rcases (show (i+1)%2=0\/(i+1+1)%2=0 by omega) with u|u
    ·rw[CharTwo.natCast_eq_mod (i+1),u,Nat.cast_zero,mul_zero]
    ·rw[CharTwo.natCast_eq_mod (i+1+1),u,Nat.cast_zero,mul_zero,zero_mul]
  ·apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro j
   rw[coeff_derivative,<-Nat.cast_succ,CharTwo.natCast_eq_mod,coeff_dXBi]
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   ·rw[<-two_mul] at e
    rw[e,show (2*k).succ%2=1 by omega,Nat.cast_one,mul_one,(zt4 ct k).2,zXc ct]
   ·rw[e,show (2*k+1).succ%2=0 by omega,Nat.cast_zero,mul_zero,zGG,map_zero]
end ug1
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
include NL in
theorem uDh6 (v:Curve L) (pl:Plane51 v.h v.f) (prim:v.Prim) (an:v.a≠0)
  (rn:resultant v.f v.h 5 4≠0)
  (U:Finset K) (ne:U.Nonempty) (y:K-> EL) (r:K->ℕ)
  (reg:∀ j∈U,high 0 (y j))
  (graph:∀j∈U,V(y j) v.f=V(y j) v.h*dL.d1 (y j))
  (hr:∀j∈U,high (r j) (V(y j) v.h))
  (he:∀j∈U,¬high (r j+1) (V(y j) v.h)):
  ∃ (R:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (T:K->ℕ),
   29*(R false).cost+21*(R true).cost<=50*64*(resultant v.f v.h 5 4).rootMultiplicity 0/\
   ∀j∈U,r j<= T j/\T j<=2*r j/\
    ∀plan:Bool,zR2 (R plan) v.h v.f dL (y j)
      ((if plan then 6 else 8)*r j+(if plan then T j else 0)) (T j):=by
  let B:=U.sup r
  obtain ⟨g,ga,gp,gn,m,f,h,q⟩:=uBDh NL v prim an rn U y r B reg graph hr he
   (fun j hj=>Finset.le_sup (f:=r) hj)
  let a:Scene g B v.h v.f:=⟨0,pl,root51,by simpa using f,by simpa using h⟩
  obtain ⟨i,hi⟩:=ne
  letI:Nonempty (g.Sect B):=⟨(q i hi).choose⟩
  have q':=q
  choose! s eq using q'
  obtain ⟨R,c,w⟩:=Scene.load NL a false 0 false (U.image s)
   ⟨ga,gp,gn,by intro h;contradiction⟩
  rw[m,bounty] at c
  let T (j:K):=zvO false (s j).M (s j).r B
  refine ⟨R,T,by simpa only [Bool.false_eq_true,ite_false,zero_add,mul_assoc] using c,?_⟩
  intro j hj
  have b:=uBDa false (s j) gp
  have e:=(eq j hj).1
  change 3*(s j).r<=2*T j/\T j<=2*(s j).r at b
  refine ⟨by omega,by omega,?_⟩
  intro plan
  by_cases pos:0<(s j).r
  ·left
   have g0:high (8*B+100) (y j-ψ (a.point (s j))):=by
    simpa [a,Scene.point] using (eq _ hj).2
   have k:=w _ (Finset.mem_image_of_mem s hj) (y j) (graph j hj) g0 (Or.inr pos) plan
   rw[<-e]
   cases plan<;> simpa [Grove.earned,whM,T] using k
  ·exact Or.inr ⟨by split_ifs<;> omega,reg j hj⟩
end ugI
namespace ug1
open ucH.uco.ug1
theorem uCXX (D:ubN) (ct:ChartNative47 D) (ix:ℕ):
  let W:=1048575+ix
  ∃ (δ:ℕ) (v:Curve L),δ<=4*ix+2/\v.a≠0/\v.Prim/\
   resultant v.f v.h 5 4≠0/\
   rootMultiplicity 0 (resultant v.f v.h 5 4)+D.ResY.natDegree+16*ix+4<=(20*1048575+9*cost D-4)+9*δ/\
   View W (4*1048575+cost D+δ) (N47.h D) (N47.f D) v.h v.f:=by
  intro W
  have wt:5242875<= D.W_F+1:=D.hWF_lo
  have hh:H D=4*1048575+cost D:=by unfold N47.H cost;rw[show wY=1048575 from rfl];omega
  have rr:R D=20*1048575+9*cost D-4:=by
   clear*-wt
   unfold R N47.H cost
   rw[show wY=1048575 from rfl]
   generalize D.W_F=z at wt ⊢
   norm_num
   omega
  have deg:(uho D).natDegree=D.ResY.natDegree:=by
   unfold uho h f
   rw[resultant_map_map,coe_mapRingHom,natDegree_map]
   rfl
  rw[<-rr,<-hh,<-deg]
  obtain ⟨T,k,m,q⟩:=least ct ix
  obtain ⟨n,d⟩:=zUd ct k (by omega)
  obtain ⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor ct (by omega))
  subst T
  have pl:Plane51 (N47.h D) (N47.f D):=by
   have native:=u2T D
   constructor
   ·rw[h,derivative_map,native.hy,Polynomial.map_zero]
   ·rw[f,<-mapDx,native.fx,Polynomial.map_zero]
   ·rw[f,h,derivative_map,native.fy,mapDx]
  refine ⟨δ,_,by omega,qzF ct _ _,q,n,?_,
    ⟨by omega,Nat.even_iff.mpr k.1,k.caps.1,k.caps.2,zGe ct _ _,qb1 ct k,pl,uBA9 ct k⟩⟩
  unfold R N47.H at *
  omega
theorem uD0M (ct:ChartNative47 D) (ix:ℕ)
  (roof:ix=0\/LinearJet.Pencil.Reduced.uez.uj3 D ix):
  ∃T:ℕ,At D (1048575+ix) T/\T<= H D+2:=by
 rcases roof with rfl|roof
 ·simpa using upper ct 0
 let T:=H D+1+(H D+1+(1048575+ix))%2
 have q:H D+1<= T/\T<= H D+2:=by unfold T;omega
 have wt:5242875<= D.W_F+1:=D.hWF_lo
 refine ⟨T,⟨by unfold T;omega,?_,?_⟩,q.2⟩
 ·intro j n
  have d:=le_natDegree_of_ne_zero n
  have:=ct.hc
  let i:Fin 3:=⟨j,by omega⟩
  have s:=(u07 roof i).1
  have hz:D.f1.coeff (2*j)=D.gj i:=D.ukh i
  rw[h,coeff_map,hz,coe_mapRingHom,natDegree_map]
  rw[Nat.mul_add]
  change (D.gj i).natDegree+(2*j*wY+wY)+2*j*ix<=D.W_F+1 at s
  clear*-q s wt;unfold N47.H at q;unfold wY at s
  omega
 intro j n
 have d:=le_natDegree_of_ne_zero n
 have:=ct.fc
 let i:Fin 3:=⟨j,by omega⟩
 have s:=(u07 roof i).2
 have hz:D.f0.coeff (2*j)=Mi D i:=D.uvp i
 rw[f,coeff_map,hz,coe_mapRingHom,natDegree_map]
 rw[Nat.mul_add]
 change (Mi D i).natDegree+2*j*wY+2*j*ix<=D.W_F+ix at s
 rw [<-Nat.add_assoc (Mi D i).natDegree]
 refine le_trans (Nat.add_le_add_right s 2) ?_
 clear*-q wt
 unfold N47.H at q
 omega
theorem uCSI (ct:ChartNative47 D) (ix:ℕ) (roof:ix=0\/LinearJet.Pencil.Reduced.uez.uj3 D ix):
  let W:=1048575+ix
  ∃T:ℕ,At D W T/\T<= H D+2/\(curve D W T).Prim:=by
  intro W
  obtain ⟨m,e,k⟩:=uD0M ct ix roof
  have ex:∃T,At D W T:=⟨m,e⟩
  have u:=Nat.find_spec ex
  refine ⟨_,u,(Nat.find_min' ex e).trans k,?_⟩
  by_contra x
  have q:=Nat.find_min' ex (zXm ct u (by unfold W;omega) x)
  have b:=u.large ct
  unfold W at b
  omega
theorem uCXY (D:ubN) (ct:ChartNative47 D) (ix:ℕ) (roof:ix=0\/LinearJet.Pencil.Reduced.uez.uj3 D ix):
  let W:=1048575+ix
  ∃ (δ:ℕ) (v:Curve L),δ<=2/\v.a≠0/\v.Prim/\
   resultant v.f v.h 5 4≠0/\
   rootMultiplicity 0 (resultant v.f v.h 5 4)+D.ResY.natDegree+16*ix+4<=(20*1048575+9*cost D-4)+9*δ/\
   View W (4*1048575+cost D+δ) (N47.h D) (N47.f D) v.h v.f:=by
  intro W
  have wt:5242875<= D.W_F+1:=D.hWF_lo
  have hh:H D=4*1048575+cost D:=by unfold N47.H cost;rw[show wY=1048575 from rfl];omega
  have rr:R D=20*1048575+9*cost D-4:=by
   clear*-wt
   unfold R N47.H cost
   rw[show wY=1048575 from rfl]
   generalize D.W_F=z at wt ⊢
   norm_num
   omega
  have deg:(uho D).natDegree=D.ResY.natDegree:=by
   unfold uho h f
   rw[resultant_map_map,coe_mapRingHom,natDegree_map]
   rfl
  rw[<-rr,<-hh,<-deg]
  obtain ⟨T,k,m,q⟩:=uCSI ct ix roof
  obtain ⟨n,d⟩:=zUd ct k (by omega)
  obtain ⟨δ,e⟩:=Nat.exists_eq_add_of_le (k.floor ct (by omega))
  subst T
  have pl:Plane51 (N47.h D) (N47.f D):=by
   have native:=u2T D
   constructor
   ·rw[h,derivative_map,native.hy,Polynomial.map_zero]
   ·rw[f,<-mapDx,native.fx,Polynomial.map_zero]
   ·rw[f,h,derivative_map,native.fy,mapDx]
  refine ⟨δ,_,by omega,qzF ct _ _,q,n,?_,
    ⟨by omega,Nat.even_iff.mpr k.1,k.caps.1,k.caps.2,zGe ct _ _,qb1 ct k,pl,uBA9 ct k⟩⟩
  unfold R N47.H at *
  omega
end ug1
namespace ugI
local notation "EL" =>FractionRing L[X]
local notation "V("y")" =>eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" =>FractionRing K[X]
local notation "E("y")" =>eval₂RingHom φ y
open ucH.uco.ug1
local notation "σ" =>liftRat K L
variable {U:Finset K} {P S:K-> K[X]} {r t u g:K[X]} {ix loss:ℕ}
variable (a:udI D U P S r t u g ix loss)
def jJ6 (D:ubN) (U:Finset K) (P S:K-> K[X]) (t:K[X]) (ix δ:ℕ) (h' f':BiPoly L)
  (F:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (dL:Hasse EL) (y:K-> EK) (T:K->ℕ):=
  ∀j∈U,∃R:ℕ,
   R+(weI D (P j) (S j*t)).natDegree=4*1048575+cost D+δ+4*(S j*t).natDegree/\
   R<= T j/\T j<=2*R/\
   ∀plan:Bool,zR2 (F plan) h' f' dL (revTag (1048575+ix) (σ (y j)))
      ((if plan then 6 else 8)*R+(if plan then T j else 0)) (T j)
include a N NL in
theorem Fnh (roof:ix=0\/LinearJet.Pencil.Reduced.uez.uj3 D ix) (ct:ChartNative47 D) (ne:U.Nonempty) (y:K-> EK)
  (eq:∀j∈U,φ (P j)=φ (S j*t)*y j)
  (dy:∀j∈U,E(y j) D.f0=E(y j) D.f1*d.d1 (y j)):
  ∃ (δ:ℕ) (h' f':BiPoly L) (F:Bool-> _root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (T:K->ℕ),
   δ<=2/\
   29*(F false).cost+21*(F true).cost+50*64*(D.ResY.natDegree+16*ix+4) <=
    50*64*((20*1048575+9*cost D-4)+9*δ)/\
   View (1048575+ix) (4*1048575+cost D+δ) (N47.h D) (N47.f D) h' f'/\
   jJ6 D U P S t ix δ h' f' F dL y T:=by
  obtain ⟨δ,v,de,an,prim,rn,res,b⟩:=ug1.uCXY D ct ix roof
  let zeta:=fun j=>revTag (1048575+ix) (σ (y j))
  let Q:=fun j=>S j*t
  let A:=fun j=>weI D (P j) (Q j)
  let M:=4*1048575+cost D+δ
  let H:=fun j=>M+4*(Q j).natDegree
  let s:=fun j=>H j-(A j).natDegree
  have reg (j:K) (hj:j∈U):high 0 (zeta j):=by
   have e:ψ ((P j).map ι)=ψ ((Q j).map ι)*σ (y j):=by
    simpa only [map_mul,unS,coe_mapRingHom,Q,Polynomial.map_mul] using congrArg (σ) (eq j hj)
   apply uBPo e (udI.mapped (a.qn hj))
   unfold Q
   rw[natDegree_map,natDegree_map,natDegree_mul (a.base j hj).1 a.tn]
   have:=a.deg j hj
   omega
  have graph (j:K) (hj:j∈U):V(zeta j) v.f=V(zeta j) v.h*dL.d1 (zeta j):=by
   apply b.dir NL
   have e:=congrArg (σ) (dy j hj)
   rw[map_mul,urU,urU,(uAA6 N NL _).1] at e
   exact e
  have p (j:K) (hj:j∈U):(A j).natDegree<= H j/\
    high (s j) (V(zeta j) v.h)/\¬high (s j+1) (V(zeta j) v.h):=by
   have e:ψ ((A j).map ι)=ψ ((Q j).map ι)^4*V(σ (y j)) (N47.h D):=by
    simpa only [map_mul,map_pow,unS,urU,coe_mapRingHom,A,Q,Polynomial.map_mul]
     using congrArg (σ) (qiK D _ _ _ (eq j hj)).1
   have z:=uAuY e (udI.mapped (a.qn hj)) (udI.mapped (a.graph j hj).2)
    (b.hEq _) ((reg j hj).ev v.h)
   rw[natDegree_map,natDegree_map] at z
   exact z
  obtain ⟨F,T,c,pay⟩:=uDh6 NL v b.pl' prim an rn U ne zeta s reg graph
   (fun j hj=>(p j hj).2.1) (fun j hj=>(p j hj).2.2)
  refine ⟨δ,v.h,v.f,F,T,de,by omega,b,?_⟩
  intro j hj
  exact ⟨s j,Nat.sub_add_cancel (p j hj).1,pay j hj⟩
end ugI
end
end
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
end
end UnitBlockDarbouxReflectSky51
section UnitBlockDarbouxReflectPlans51
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco
open Polynomial ubi FifthJet Jet51 Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
local notation "V("p")" =>eval₂RingHom φ p
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
theorem Recovered.uBjN (z:Recovered d h f B g 1300 s) (big:12000<s.card)
  (Q:Block K) (q:Q.holds h d s) (bc:Q.cap 124):
  Q.top*B^8+Q.mid*B^4*(g^2)^4=Q.e*(g^2)^8:=by
 obtain ⟨t,tn,td,eq⟩:=z.track
 have y:=z.bn
 have x:(g^2).natDegree<=1300:=by rw[natDegree_pow];exact z.gn
 have x4:((g^2)^4).natDegree<=5200:=by rw[natDegree_pow];omega
 have x8:((g^2)^8).natDegree<=10400:=by rw[natDegree_pow];omega
 have y4:(B^4).natDegree<=5200:=by rw[natDegree_pow];omega
 have y8:(B^8).natDegree<=10400:=by rw[natDegree_pow];omega
 have j0:=dm bc.2.2 y8
 have j1:=dm (dm bc.1 y4) x4
 have cp:=ds (da j0 j1) (dm bc.2.1 x8)
 apply sub_eq_zero.mp
 apply (mul_eq_zero.mp (sep (c:=s) ((dm td cp).trans_lt (by omega)) ?_)).resolve_left tn
 intro u hu
 rw[map_mul]
 by_cases n:V(u) t=0
 ·rw[n,zero_mul]
 have xb:V(u) B=V(u) (g^2)*«Z» h d u:=by
  rw[map_pow]
  exact mul_left_cancel₀ n (by rw[<-mul_assoc];exact eq u hu)
 simp only[map_sub,map_add,map_mul,xb,map_pow,q u hu]
 ring
omit [CharP K 2] in
theorem xOt {A B C P Q:BiPoly K} (cp:IsRelPrime P Q) (qn:Q≠0)
 (e:A*P^2+B*P*Q=C*Q^2):
  Q∣A/\(A=0-> Q∣B):=by
 refine ⟨?_,?_⟩
 ·apply (cp.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
  exact ⟨C*Q-B*P,by linear_combination e⟩
 ·intro a
  apply cp.symm.dvd_of_dvd_mul_right
  refine ⟨C,?_⟩
  apply mul_right_cancel₀ qn
  rw[a,zero_mul,zero_add] at e
  linear_combination e
theorem Recovered.uAp7 (z:Recovered d h f B g 1300 s) (big:12000<s.card)
  (Q:Block K) (q:Q.holds h d s) (bc:Q.cap 124)
  (m:Q.mid.natDegree<=69) (t:Q.top.natDegree<=14)
  (nz:Q.mid=0-> Q.e=0-> Q.top=0->False):
  g.natDegree<=8/\B.natDegree<=31:=by
 have e:=z.uBjN big Q q bc
 have gn:=pow_ne_zero 2 z.jet.gn
 have g4n:=pow_ne_zero 4 gn
 have rel4:IsRelPrime (B^4) ((g^2)^4):=z.rel.pow_left.pow_right
 have e':Q.top*(B^4)^2+Q.mid*(B^4)*((g^2)^4)=Q.e*((g^2)^4)^2:=by
  linear_combination e
 constructor
 ·obtain ⟨w,x⟩:=xOt rel4 g4n e'
  have bound (U:BiPoly K) (small:U.natDegree<=69) (dv:(g^2)^4∣U) (un:U≠0):g.natDegree<=8:=by
   have h:=natDegree_le_of_dvd dv un
   rw[natDegree_pow,natDegree_pow] at h;omega
  by_cases ht:Q.top=0
  case neg=>exact bound _ (t.trans (by decide)) w ht
  apply bound _ m (x ht)
  intro hm
  rw[ht,hm,zero_mul,zero_mul,zero_mul,zero_add] at e'
  exact nz hm ((mul_eq_zero.mp e'.symm).resolve_right (pow_ne_zero _ g4n)) ht
 by_cases bn:B=0
 ·simp[bn]
 have b4n:=pow_ne_zero 4 bn
 have rev:Q.e*((g^2)^4)^2+Q.mid*((g^2)^4)*(B^4)=Q.top*(B^4)^2:=by
  rw[<-e']
  linear_combination (Q.mid*(B^4)*((g^2)^4))*CharTwo.two_eq_zero (R:=BiPoly K)
 obtain ⟨w,x⟩:=xOt rel4.symm b4n rev
 by_cases ee:Q.e=0
 case neg=>
  have h:=natDegree_le_of_dvd w ee
  rw[natDegree_pow] at h
  have:=bc.2.1;omega
 have hm:Q.mid≠0:=by
  intro em
  simp only[em,ee,zero_mul,add_zero] at rev
  exact nz em ee ((mul_eq_zero.mp rev.symm).resolve_right (pow_ne_zero _ b4n))
 have h:=natDegree_le_of_dvd (x ee) hm
 rw[natDegree_pow] at h
 omega
end ProximityPrize.SubmissionBinaryLower.ucH.uco
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH.uco.ufD.Layout
open Polynomial Module ubi FifthJet Jet51
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
private theorem uDJ1 {dmax:ℕ} {F A:Type} [Field F] (s:Finset F) (f:F->A->F)
  (S:Finset (A->F)) (cnt:S.card<=dmax) (inc:∀y∈s,f y∈Submodule.span F (↑S:Set (A->F))):
  ∃t⊆s,t.card<=dmax/\∀u:A,(∀y∈t,f y u=0)->∀y∈s,f y u=0:=by
 let v:s->A->F:=fun y=>f y
 obtain ⟨κ,a,ha,hsp,hli⟩:=exists_linearIndependent' F v
 let _:Fintype κ:=Fintype.ofInjective a ha
 have hcard:=finrank_span_eq_card hli
 rw[hsp] at hcard
 have sub:Submodule.span F (Set.range v)<=Submodule.span F (↑S:Set (A->F)):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact inc y y.prop
 have le:Fintype.card κ<=dmax:=by
  rw[<-hcard]
  apply le_trans (Submodule.finrank_mono sub)
  exact (finrank_span_le_card _).trans (by simpa using cnt)
 refine ⟨Finset.univ.image (fun i=>(a i).val),?_,Finset.card_image_le.trans (by simpa using le),?_⟩
 ·intro y hy
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
  exact (a i).prop
 intro u test y hy
 let L:(A->F)→ₗ[F] F:=LinearMap.proj u
 have kill:Submodule.span F (Set.range v)<=LinearMap.ker L:=by
  rw[<-hsp]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (test _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
 have m:v ⟨y,hy⟩∈Submodule.span F (Set.range v):=Submodule.subset_span ⟨_,rfl⟩
 exact LinearMap.mem_ker.mp (kill m)
variable {K:Type} [Field K] [CharP K 2]
local notation "E" =>FractionRing K[X]
local notation "φ" =>algebraMap K[X] E
local notation "V("y")" =>eval₂RingHom φ y
variable (b:Layout) (h f:BiPoly K) (r μ:K[X])
omit [CharP K 2] in
theorem uArl (pc:b.col 2<=12) (s:Finset E):
  ∃t⊆s,t.card<=11/\∀u:b.space K,(∀y∈t,V(y) ((b.family h f r μ).top u)=0)->
   ∀y∈s,V(y) ((b.family h f r μ).top u)=0:=by
 let a (j:Fin 3) (k:Fin 2) (l:ℕ) (u:b.space K):=φ ((b.base j k u).coeff (2*l))
 let marks (j:Fin 3) (k:Fin 2):=(Finset.range (b.n j k+1)).image (a j k)
 let S:=marks 2 0∪marks 2 1
 have bound (j:Fin 3) (k:Fin 2):(marks j k).card<=b.n j k+1:=
  Finset.card_image_le.trans (Finset.card_range _).le
 have count:S.card<=11:=by
  have v:=Finset.card_union_le (marks 2 0) (marks 2 1)
  have t:=bound 2 0
  have w:=bound 2 1
  unfold col at pc
  unfold S
  omega
 refine uDJ1 s (fun y u=>V(y) ((b.family h f r μ).top u)) S count ?_
 intro y _
 let U:=Submodule.span E (↑S:Set (b.space K->E))
 have pay (j:Fin 3) (k:Fin 2) (inc:marks j k⊆S):
   (fun u=>V(y) (b.pol r μ j k u))∈U:=by
  let term (l:ℕ):=φ (r^(2*(b.M-24*j.val-2*k.val-l)))*(y+φ μ)^(2*l)
  have eq:(fun u=>V(y) (b.pol r μ j k u))=
    ∑l∈Finset.range (b.n j k+1),term l • a j k l:=by
   funext u
   simp only[pol,LinearMap.comp_apply,turn,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,map_mul,map_pow,map_add,evX,evC,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,term,a]
   apply Finset.sum_congr rfl
   intro l _
   ring
  rw[eq]
  exact U.sum_mem fun l hl=>U.smul_mem _ (Submodule.subset_span (inc (Finset.mem_image_of_mem _ hl)))
 have colM (j:Fin 3) (c₀:marks j 0⊆S) (c₁:marks j 1⊆S):
   (fun u=>V(y) (b.combined h f r μ j u))∈U:=by
  have e:=U.add_mem (pay j 0 c₀) (U.smul_mem (V(y) (R51 h f)) (pay j 1 c₁))
  change (fun u=>V(y) (b.pol r μ j 0 u+R51 h f*b.pol r μ j 1 u))∈U
  simp only[map_add,map_mul]
  exact e
 exact colM 2 Finset.subset_union_left Finset.subset_union_right
end
end ProximityPrize.SubmissionBinaryLower.ucH.uco.ufD.Layout
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
section
open Module unc
theorem xTv (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  E(u.wes y) (x.d u.z u.hz.mem).D.f1 ≠0:=by
 let D:=(x.d u.z u.hz.mem).D
 have n:=w.fn y (u.good y hy).mem
 change graph w y≠0 at n
 rw[zJ7 p w (u.good y hy).mem] at n
 have h:weI D (u.numer y) (u.denom y)≠0:=by
  rw[u.qxD x hy]
  exact mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
   (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n))
 have k:=(_root_.map_ne_zero_iff φ (IsFractionRing.injective K[X] RatK)).mpr h
 rw[(qiK D _ _ _ (u.Xgj hy)).1] at k
 exact right_ne_zero_of_mul k
end
section
open Module
include N in
theorem uDhi (x:Pin f w g P Az)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (sub:U⊆u.V)
  (many:12000<(U.image u.wes).card)
  (V₀:Finset K) (ss:V₀⊆U) (nm:140<=(V₀.image u.wes).card)
  (F:uoK K M) (inj:F.faithful)
  (flat:F.flat (x.d u.z u.hz.mem).D.f1 (x.d u.z u.hz.mem).D.f0)
  (tc:let D:=(x.d u.z u.hz.mem).D
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (mc:∀a,(F.mid a).natDegree<=69)
  (pc:∀a,(F.top a).natDegree<=14)
  (kp:0< k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    ∀y∈U,let r:=u.wes y
       let z:=uiC D.f1 D.f0 d r
       (∀a,F.out r z a=0)/\(y∈V₀->paid k (F.four r)))
  (topRows:∀w:Finset RatK,∃t⊆w,t.card<=11/\∀a,(∀y∈t,E(y) (F.top a)=0)->
   ∀y∈w,E(y) (F.top a)=0)
  (room:11*k< finrank K M):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.wes/\(U.image u.wes).card<=T.card/\
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 let D:=(x.d u.z u.hz.mem).D
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 have qq:∀a,∀y∈U.image u.wes,F.out y (uiC D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact (ok z hz).1 a
 have recov:∃ A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 (U.image u.wes):=by
  refine uAuo N (u2T D) hn (fun a=>(uiP a).mp)
   (D.uhq.trans_le (by decide:4<=5)) D.uj0 many ?_ ?_
   F inj flat qq tc pc kp (V₀.image u.wes) (Finset.image_mono _ ss) nm ?_ topRows room
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.zTt N x (sub hz)
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact u.xTv x (sub hz)
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z (ss hz)).2 hz
 obtain ⟨A,a,recov⟩:=recov
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.holds D.f1 d (U.image u.wes):=F.ok v (qq v)
 exact ⟨_,Finset.Subset.refl _,le_rfl,A,a,recov,recov.uAp7 many Q q (tc v) (mc v) (pc v)
    (fun zm ze zt=>vn (F.shiftInj _ inj v zm ze zt))⟩
end
section
open ufD
theorem uDy2 (rt:IsCoprime (p.r u.z) v.t):
  ∃μ:K[X],μ.natDegree<=(p.r u.z).natDegree/\
    ∀ y:K,p.r u.z∣u.numer y+μ*u.denom y:=by
  have h:IsCoprime (p.r u.z) p.r₁:=p.cop.add_mul_right_left _
  obtain ⟨μ,md,hd⟩:=xDX (p.r u.z) (p.r₁*v.t) v.V u.hz.rn (h.mul_right rt)
  refine ⟨μ,md,fun y=>?_⟩
  have z:u.numer y+μ*u.denom y=
    p.r u.z*(v.t*(w.P y+μ))+(C (u.z^q)+C (y^q))*(v.V+μ*(p.r₁*v.t)):=by
   change p.r u.z*v.t*w.P y+(C (u.z^q)+C (y^q))*v.V+μ*(p.r y*v.t)=_
   unfold LinearJet.Pencil.r LinearJet.x
   linear_combination -(C (u.z^q)*μ*p.r₁*v.t)*CharTwo.two_eq_zero (R:=K[X])
  rw[z]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
theorem uBAJ {y:K} (hy:y∈u.V):
  (u.numer y).natDegree<=1048575+(p.r u.z).natDegree+v.t.natDegree+uez.excess v u.z:=by
 have ud:(v.u u.z y).natDegree<= v.V.natDegree:=by
  change ((C (u.z^q)+C (y^q))*v.V).natDegree<=_
  rw[<-map_add]
  exact natDegree_C_mul_le _ _
 have pd:=w.pd y (u.good y hy).mem
 have t:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.r u.z) (q:=v.t))
  (le_refl (w.P y).natDegree))
 unfold numer uez.excess
 rw[show wY=1048575 from rfl]
 exact (natDegree_add_le _ _).trans (by omega)
theorem uCSN (x:Pin f w g P Az) (safe:uez.safe v g u.z)
  {y:K} (hy:y∈u.V):
  let D:=(x.d u.z u.hz.mem).D
  (weI D (u.numer y) (u.denom y)).natDegree <=
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=by
 intro D
 obtain ⟨a,b⟩:=safe
 rw[x.a _ u.hz.mem] at a
 rw[x.b _ u.hz.mem] at b
 have t:g.WF-5242874=cost D:=by
  rw[<-(x.d u.z u.hz.mem).weight]
  change D.W_F-5242874=D.W_F+1-5242875
  omega
 rw[t] at a b
 have c:=(degABC D).2.2
 have nd:=u.uBAJ hy
 have bd:=u.u2I hy
 have ea:(D.gj 2).natDegree+4*uez.excess v u.z<= cost D:=a
 have eb:(D.gj 1).natDegree+2*uez.excess v u.z<= cost D+2*1048575:=b
 have ec:(D.gj 0).natDegree<= cost D+4*1048575:=c
 have m1:=natDegree_mul_le (p:=D.gj 2) (q:=u.numer y^4)
 have m2:=natDegree_mul_le (p:=D.gj 1) (q:=u.numer y^2)
 have m3:=natDegree_mul_le (p:=D.gj 1*u.numer y^2) (q:=u.denom y^2)
 have m4:=natDegree_mul_le (p:=D.gj 0) (q:=u.denom y^4)
 rw[natDegree_pow] at m1 m2 m3 m4
 unfold weI
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))
end
section
open ufD Module
include N in
theorem uDhg (x:Pin f w g P Az)
  (b:Layout) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (sub:U⊆u.V)
  (many:12000<(U.image u.wes).card)
  (V₀:Finset K) (ss:V₀⊆U) (nm:140<=(V₀.image u.wes).card)
  (kp:0< k)
  (ok:let D:=(x.d u.z u.hz.mem).D
    let F:=b.family D.f1 D.f0 (p.r u.z) μ
    ∀y∈U,let r:=u.wes y
       let z:=uiC D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)/\(y∈V₀->paid k (fun a:V=>F.four r a.val)))
  (room:11*k< finrank K V) (nc:b.ceiling<=124) (mc:b.col 1<=69) (pc:b.col 2<=12):
  let D:=(x.d u.z u.hz.mem).D
  ∃ T:Finset RatK,T⊆U.image u.wes/\(U.image u.wes).card<=T.card/\
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 let D:=(x.d u.z u.hz.mem).D
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 let F:=b.family D.f1 D.f0 (p.r u.z) μ
 let Fv:uoK K V:=
  ⟨F.mid.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have n:=u2T D
 have hd:=D.uhq.le
 have fd:=D.uj0
 refine u.uDhi N x U sub many V₀ ss nm Fv ?_ ?_ ?_ ?_ ?_ kp ok ?_ room
 ·intro a hm he ht
  exact Subtype.ext (b.faithful (p.r u.z) μ n hn u.hz.rn a.val hm he ht)
 ·exact fun a=>b.flat (p.r u.z) μ n a.val
 ·intro _ a
  have m:=b.tc (p.r u.z) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.trans nc⟩
 ·exact fun a=>(b.zKk (p.r u.z) μ a.val hd fd 1).trans mc
 ·exact fun a=>(b.zKk (p.r u.z) μ a.val hd fd 2).trans (pc.trans (by decide))
 ·intro s
  obtain ⟨T,sub,size,rows⟩:=b.uArl D.f1 D.f0 (p.r u.z) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
end
section
open ufD
def u6P (y:K) (A B:K[X]):=
  ∃ c:K[X],c≠0/\IsCoprime (p.r u.z) c/\u.numer y=c*A/\u.denom y=c*B
theorem u93 {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.u6P y A B):
  φ A=φ B*u.wes y/\B≠0/\A.natDegree<=1048575+uez.excess v u.z+B.natDegree:=by
 obtain ⟨c,cn,_,e₁,e₂⟩:=a
 have n:φ c≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr cn
 have e:=u.Xgj hy
 rw[e₁,e₂,map_mul,map_mul,mul_assoc] at e
 have bn:=u.dn hy
 rw[e₂] at bn
 refine ⟨mul_left_cancel₀ n e,right_ne_zero_of_mul bn,?_⟩
 have h:=u.u2I hy
 rw[e₂,natDegree_mul cn (right_ne_zero_of_mul bn)] at h
 by_cases an:A=0
 ·simp[an]
 have z:=u.uBAJ hy
 rw[e₁,natDegree_mul cn an] at z
 omega
theorem uDKN (x:Pin f w g P Az) (safe:uez.safe v g u.z)
  {y:K} {A B:K[X]} (hy:y∈u.V) (a:u.u6P y A B):
  let D:=(x.d u.z u.hz.mem).D
  ∃ H:K[X],H.natDegree<=4*1048575+cost D+4*v.t.natDegree/\
    φ (p.r u.z)^4*φ H=φ B^4*E(u.wes y) D.f1:=by
  intro D
  have b:=u.u93 hy a
  obtain ⟨c,cn,cp,e₁,e₂⟩:=a
  have e:weI D (u.numer y) (u.denom y)=c^4*weI D A B:=by
   rw[e₁,e₂];unfold weI;ring
  have dv:(p.r u.z)^4∣weI D A B:=by
   apply (show IsCoprime ((p.r u.z)^4) (c^4) from cp.pow).dvd_of_dvd_mul_left
   rw[<-e,u.qxD x hy]
   exact ⟨j.h u.z*v.t^4*p.form y (w.P y) 1,by ring⟩
  obtain ⟨H,he⟩:=dv
  refine ⟨H,?_,?_⟩
  ·by_cases hn:H=0
   ·simp[hn]
   have t:(weI D (u.numer y) (u.denom y)).natDegree <=
     4*1048575+cost D+4*((p.r u.z).natDegree+v.t.natDegree):=u.uCSN x safe hy
   rw[e,he,natDegree_mul (pow_ne_zero _ cn) (mul_ne_zero (pow_ne_zero _ u.hz.rn) hn),
    natDegree_mul (pow_ne_zero _ u.hz.rn) hn] at t
   simp only[natDegree_pow] at t
   omega
  ·rw[<-map_pow,<-map_mul,<-he]
   exact (qiK D _ _ _ b.1).1
include N in
theorem uDjg (x:Pin f w g P Az) {B:K-> K[X]} (ch:Chosen u g B) (U:Finset K) (sub:U⊆u.V)
  (A E₀:K-> K[X]) (divs:∀y∈U,u.u6P y (A y) (E₀ y)):
  let D:=(x.d u.z u.hz.mem).D
  let b:=(p.r u.z).natDegree
  let t:=v.t.natDegree
  let ws:=1048575+b+2*t+uez.excess v u.z
  let H:=4*1048575+cost D+4*t
  ∃ μ:K[X],μ.natDegree<= b/\∀ y∈U,Nonempty (ufD.Travel51 d D.f1 D.f0 (p.r u.z) μ
    (E₀ y) (u.wes y) (b+t) ws (ws+H) (ws+3*H-2)):=by
 intro D b t ws H
 obtain ⟨μ,md,hd⟩:=u.uDy2 ch.rt
 refine ⟨μ,md,fun y yo=>?_⟩
 have hy:=sub yo
 obtain ⟨G,gd,ge⟩:=u.uDKN x ch.safe hy (divs y yo)
 have e:=u.u93 hy (divs y yo)
 obtain ⟨c,cn,cp,ea,eb⟩:=divs y yo
 have n:=e.2.2
 have d₀:=u.u2I hy
 rw[eb,natDegree_mul cn e.2.1] at d₀
 have dv:p.r u.z∣A y+μ*E₀ y:=by
  apply cp.dvd_of_dvd_mul_left
  rw[mul_add,mul_left_comm c μ,<-ea,<-eb]
  exact hd y
 have l:=u.hz.rg
 exact travel N (u2T D) _ _ _ _ _ _ (u.zTt N x hy) e.1 ge
  u.hz.rn dv (b+t) ws H (by unfold b t;omega) (by unfold ws b t;omega)
  (by unfold ws b t;omega) (by unfold ws b t;omega) gd
end
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open ufD Module ug1 Grove
variable {L:Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] [IsGalois K L]
variable {dL:Hasse (FractionRing L[X])}
variable (N':Native (F:=L) dL)
variable {I₀ I₁ J₀ J₁:Type}
section
include N N' in
theorem uBO1 {cut bonus:ℕ} (x:Pin f w g P Az) {B:K-> K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:12000<(U.image u.wes).card)
  (V₀:Finset K) (ss:V₀⊆U) (nm:140<=(V₀.image u.wes).card)
  (A E':K-> K[X]) (divs:∀y∈U,u.u6P y (A y) (E' y))
  (red:∀y∈U,(E' y).natDegree+cut<=(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (h' f':BiPoly L)
  (view:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+uez.excess v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree<=1048575+uez.excess v u.z)
  (F:Planting L I₀ J₀) (R:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (S₀ T:ℕ) (st:48000000<= S₀)
  (offer:FB5 (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree
   v.t.natDegree (uez.excess v u.z) δ S₀ T (F.cost+R.cost) (cut+bonus))
  (ok:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈V₀->T'=T)/\T'<=12000000/\Vig (cut+bonus) F R D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.wes y)
       (1048575+uez.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree S₀ T'):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.wes/\(U.image u.wes).card<=V.card/\
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
  intro D
  obtain ⟨Q,k,ws,dd,rr,ww,mm,ce,mc,pc,kp,p₀,p₁,rk⟩:=offer
  obtain ⟨m,md,tt⟩:=u.uDjg N x ch U sub A E' divs
  let ι:=algebraMap K L
  let a:=mapRingHom ι
  have span:Span Q (1048575+uez.excess v u.z) (4*1048575+cost D)
     (p.r u.z).natDegree v.t.natDegree δ:=
   ⟨by omega,mm,dd,by omega,rr,ww,bw,view.even⟩
  have tn:a v.t≠0:=Polynomial.map_ne_zero v.tn
  obtain ⟨W,wd,valid⟩:=(uBEl N' span view F R (p.r u.z) m).add (Layout.Fyi Q tn mm ce mc (pc.trans (by decide)))
  have td:(a v.t).natDegree=v.t.natDegree:=natDegree_map ι
  rw[td] at wd
  let V:Submodule K (Q.space K):=Q.projSub W
  have le:finrank L W<= finrank K V:=Q.uBCM W
  rw[Layout.dim] at wd
  have rank:11*k< finrank K V:=by omega
  refine u.uDhg N x Q m V U sub many V₀ ss nm kp ?_ rank ce mc pc
  intro _ _ y hy
  obtain ⟨tr⟩:=tt y hy
  have trav:Travel51 d D.f1 D.f0 (p.r u.z) m (E' y) (u.wes y) Q.D Q.ws Q.R Q.W:=
   ⟨tr.a,tr.e,tr.g,by rw[dd];exact tr.bd,by rw[dd,ws];exact tr.ad,
    by rw[dd,rr,ws];exact tr.ed.trans (by omega),
    by rw[dd,ww,ws];exact tr.gd.trans (by omega),tr.ae,tr.er,tr.gw⟩
  have dy:u7E D.f1 D.f0 (u.wes y) dL:=by
   unfold u7E
   rw[<-urU,<-urU,<-(uAA6 N N' _).1,<-map_mul]
   exact congrArg (liftRat K L) (u.zTt N x (sub hy))
  have hd:=u.u93 (sub hy) (divs y hy)
  obtain ⟨T',same,tu,plan⟩:=ok y hy
  rw[<-dd] at plan
  by_cases z:y∈V₀
  ·have eq:=same z
   subst T'
   have h:=zz6 N N' span view F R kp v.tn rfl trav (md.trans bw) u.hz.rn hd.2.1 rfl dy (by omega:4*T<=S₀)
    p₀ p₁ plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
   exact ⟨h.1,fun _=>h.2⟩
  have h:=zz6 N N' span view F R (show 0<k+4*T' by omega) v.tn rfl trav (md.trans bw) u.hz.rn hd.2.1 rfl dy
   (by omega:4*T'<=S₀) p₀ (by omega) plan W (fun a ha=>(valid a ha).2) (fun a ha=>(valid a ha).1)
  exact ⟨h.1,fun e=>False.elim (z e)⟩
end
section
include N N' in
theorem uDhh {cut bonus:ℕ} (x:Pin f w g P Az) {B:K-> K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:12000<(U.image u.wes).card)
  (V₀:Finset K) (ss:V₀⊆U) (nm:140<=(V₀.image u.wes).card)
  (A E':K-> K[X]) (divs:∀y∈U,u.u6P y (A y) (E' y))
  (red:∀y∈U,(E' y).natDegree+cut<=(p.r u.z).natDegree+v.t.natDegree)
  (δ:ℕ) (de:δ<=4*uez.excess v u.z+2) (h' f':BiPoly L)
  (view:let D:=(x.d u.z u.hz.mem).D
     let a:=mapRingHom (algebraMap K L)
     View (1048575+uez.excess v u.z) (4*1048575+cost D+δ)
       (D.f1.map a) (D.f0.map a) h' f')
  (bw:(p.r u.z).natDegree<=1048575+uez.excess v u.z)
  (P₀:Planting L I₀ J₀) (P₁:Planting L I₁ J₁) (R₀ R₁:_root_.ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove.Rack L) (E₀ S₀ T Debt:ℕ)
  (funds:uol (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree (uez.excess v u.z))
  (e:E₀+3*1476820=4*1048575+cost (x.d u.z u.hz.mem).D+55160)
  (s:64538800+8*E₀<= S₀+Debt) (sd:Debt<=125700)
  (tr:7273780+2*E₀+Debt<= T+231000) (tmax:T<=12000000)
  (tight:13631475+4*(p.r u.z).natDegree+17*v.t.natDegree+uez.excess v u.z+3*cost (x.d u.z u.hz.mem).D+3*δ<=2*T)
  (tax:uol.jPx (cost (x.d u.z u.hz.mem).D) (p.r u.z).natDegree v.t.natDegree
   (uez.excess v u.z) δ S₀ T E₀ cut (P₀.cost+R₀.cost) (P₁.cost+R₁.cost) bonus)
  (pay₀:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈V₀->T'=T)/\T'<=12000000/\Vig (cut+bonus) P₀ R₀ D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.wes y)
       (1048575+uez.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree S₀ T')
  (pay₁:let D:=(x.d u.z u.hz.mem).D
     ∀y∈U,∃T':ℕ,(y∈V₀->T'=T)/\T'<=12000000/\Vig (cut+bonus) P₁ R₁ D.f1 D.f0 h' f' (p.r u.z) (E' y) v.t dL (u.wes y)
       (1048575+uez.excess v u.z) ((p.r u.z).natDegree+v.t.natDegree) v.t.natDegree (S₀+T+8*cut-(7273780+2*E₀)) T'):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.wes/\(U.image u.wes).card<=V.card/\
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V/\g.natDegree<=8/\A.natDegree<=31:=by
  rcases funds.offers de e s sd tr tight tax with a|b
  ·exact u.uBO1 N N' x ch U sub many V₀ ss nm A E' divs red δ h' f' view bw P₀ R₀ _ _ (by omega) a pay₀
  ·exact u.uBO1 N N' x ch U sub many V₀ ss nm A E' divs red δ h' f' view bw P₁ R₁ _ _ (by omega) b pay₁
end
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitBlockDarbouxReflectPlans51
section UnitPlainSharp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
open ProximityPrize.SubmissionBinaryLower.ucH
open FifthJet uco Twin.Cool.Link.Root
namespace ubr
noncomputable section
local notation "φ" =>algebraMap K[X] RatK
local notation "E("y")" =>eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open ufD Module ug1 Grove
local notation "L" =>AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open uc3
open LinearJet.Pencil.Reduced.Equiv
local notation "ι" =>algebraMap K L
local notation "Ω" =>FractionRing L[X]
local notation "ψ" =>algebraMap L[X] Ω
local notation "V("y")" =>eval₂RingHom ψ y
namespace urt
include N in
theorem uDK7 (D:ubN) (tag:K-> RatK)
  {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)/\E(tag y) D.f1≠0)
  (many:12000<(U.image tag).card)
  (F:uoK K M) (inj:F.faithful)
  (flat:F.flat D.f1 D.f0)
  (tc:
    ∀a,(F.shift (S51 D.f1 D.f0) a).cap 124)
  (mc:∀a,(F.mid a).natDegree<=69)
  (pc:∀a,(F.top a).natDegree<=14)
  (kp:0< k)
  (ok:
    ∀y∈U,let r:=tag y
       let z:=uiC D.f1 D.f0 d r
       (∀a,F.out r z a=0)/\paid k (F.four r))
  (topRows:∀w:Finset RatK,∃t⊆w,t.card<=11/\∀a,(∀y∈t,E(y) (F.top a)=0)->
   ∀y∈w,E(y) (F.top a)=0)
  (room:11*k< finrank K M):
  ∃ T:Finset RatK,T⊆U.image tag/\(U.image tag).card<=T.card/\
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 have qq:∀a,∀y∈U.image tag,F.out y (uiC D.f1 D.f0 d y) a=0:=by
  intro a y hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact (ok z hz).1 a
 have recov:∃ A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 (U.image tag):=by
  refine uAuo N (u2T D) hn (fun a=>(uiP a).mp)
   (D.uhq.trans_le (by decide:4<=5)) D.uj0 many ?_ ?_
   F inj flat qq tc pc kp _ (Finset.Subset.refl _) (by omega) ?_ topRows room
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).1
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (dy z hz).2
  ·intro y hy
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact (ok z hz).2
 obtain ⟨A,a,recov⟩:=recov
 haveI:Nontrivial M:=finrank_pos_iff.mp (by omega:0< finrank K M)
 obtain ⟨v,vn⟩:=exists_ne (0:M)
 let Q:=F.shift (S51 D.f1 D.f0) v
 have q:Q.holds D.f1 d (U.image tag):=F.ok v (qq v)
 exact ⟨_,Finset.Subset.refl _,le_rfl,A,a,recov,recov.uAp7 many Q q (tc v) (mc v) (pc v)
    (fun zm ze zt=>vn (F.shiftInj _ inj v zm ze zt))⟩
include N in
theorem uCSA (D:ubN) (tag:K-> RatK)
  (b:Layout) (μ:K[X]) (V:Submodule K (b.space K))
  {k:ℕ} (U:Finset K) (dy:∀y∈U,E(tag y) D.f0=E(tag y) D.f1*d.d1 (tag y)/\E(tag y) D.f1≠0)
  (many:12000<(U.image tag).card)
  (kp:0< k)
  (ok:
    let F:=b.family D.f1 D.f0 (1:K[X]) μ
    ∀y∈U,let r:=tag y
       let z:=uiC D.f1 D.f0 d r
       (∀a:V,F.out r z a.val=0)/\paid k (fun a:V=>F.four r a.val))
  (room:11*k< finrank K V) (nc:b.ceiling<=124) (mc:b.col 1<=69) (pc:b.col 2<=12):
  ∃ T:Finset RatK,T⊆U.image tag/\(U.image tag).card<=T.card/\
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 T/\g.natDegree<=8/\A.natDegree<=31:=by
 have hn:D.f1≠0:=by
  intro e
  have hy:=D.uhq
  rw[e,natDegree_zero] at hy
  contradiction
 let F:=b.family D.f1 D.f0 (1:K[X]) μ
 let Fv:uoK K V:=
  ⟨F.mid.comp V.subtype,F.e.comp V.subtype,F.top.comp V.subtype⟩
 have n:=u2T D
 have hd:=D.uhq.le
 have fd:=D.uj0
 refine uDK7 N D tag U dy many Fv ?_ ?_ ?_ ?_ ?_ kp ok ?_ room
 ·intro a hm he ht
  exact Subtype.ext (b.faithful (1:K[X]) μ n hn (one_ne_zero:(1:K[X])≠0) a.val hm he ht)
 ·exact fun a=>b.flat (1:K[X]) μ n a.val
 ·intro a
  have m:=b.tc (1:K[X]) μ a.val hd fd
  exact ⟨m.1.trans nc,m.2.1.trans nc,m.2.2.trans nc⟩
 ·exact fun a=>(b.zKk (1:K[X]) μ a.val hd fd 1).trans mc
 ·exact fun a=>(b.zKk (1:K[X]) μ a.val hd fd 2).trans (pc.trans (by decide))
 ·intro s
  obtain ⟨T,sub,size,rows⟩:=b.uArl D.f1 D.f0 (1:K[X]) μ pc s
  exact ⟨T,sub,size,fun a=>rows a.val⟩
end urt
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitPlainSharp60
end
