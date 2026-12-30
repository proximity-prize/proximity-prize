import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ub7.ulB
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
section
def height (e extra k:ℕ):ℕ:=
 if k<=13537 then 5500*e else ((111685+extra-5*k)*e+4)/8
def index (E H k j:ℕ):=(E-1048575*k)+1+((E-1048575*k+1+H*k)%2)+2*j
abbrev Rows (e extra top:ℕ):=(Σk:Fin 22338,Fin (height e extra k)) × Fin (top+1)
private def ant (e extra k:ℤ):=(2*(111689+extra)-5*(k-1))*k*e
lemma height_sum (e extra:ℕ):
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
  rw[<-Finset.sum_Ico_sub (fun k:ℕ=> ant e extra k) (show 13538<=22338 by decide),Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk=>?_
  rw[Finset.mem_Ico] at hk
  have d:8*(height e extra k)<=(111685+extra-5*k)*e+4*e:=by
   unfold height
   rw[ite_eq_right (by omega)]
   by_cases ze:e=0
   .simp[ze]
   omega
  have a:5*k<=111685+extra:=by omega
  zify [a] at d
  unfold ant
  push_cast
  linarith only[d]
 rw[<-Finset.sum_range_add_sum_Ico (height e extra) (show 13538<=22338 by decide),p]
 zify
 unfold ant at t
 push_cast at t
 linarith only[t]
lemma card_bound (e extra top:ℕ):
  2*Fintype.card (Rows e extra top)<=((197321300+2200*extra)*e)*(top+1):=by
 rw[Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,<-mul_assoc];simp only[Fintype.card_fin];rw[Fin.sum_univ_eq_sum_range (fun k=>height e extra k)]
 exact Nat.mul_le_mul_right _ (height_sum e extra)
lemma index_mem (e extra E H k a:ℕ)(d:1048575*k<= E)(f:E< a+1048575*k)(c:(a+H*k)%2=0)(cap:a+1048575*k<= E+11000*e)(b:13537< k->4*(a+1048575*k)<=4*E+(111685+extra-5*k)*e):
  ∃ j:Fin (height e extra k),index E H k j=a:=by
 refine ⟨⟨(a-(E-1048575*k+1))/2,?_⟩,?_⟩
 .unfold height
  split
  .omega
  specialize b (by omega)
  omega
 .unfold index
  simp only;omega
end
section
open ul7
structure Corner (Q:K[X][X])(w D k a:ℕ):Prop where
 nz:Q.coeff k≠0
 deg:(Q.coeff k).natDegree=a
 left: ∀j,j< k->Q.coeff j≠0->(Q.coeff j).natDegree+D*j< a+D*k
 right: ∀j,k< j->Q.coeff j≠0->(Q.coeff j).natDegree+w*j< a+w*k
omit [CharP K 2] in
lemma uAmx (P R:K[X])(m n:ℕ)(a:P.natDegree<= m)(b:R.natDegree<= n):
  (P*R).coeff (m+n)=P.coeff m*R.coeff n:=by
 rw[coeff_mul,Finset.sum_eq_single_of_mem (m,n) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)]
 .intro x hx ne
  rw[Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h:m< x.1
  .rw[coeff_eq_zero_of_natDegree_lt (a.trans_lt h),zero_mul]
  rw[coeff_eq_zero_of_natDegree_lt (b.trans_lt (show n< x.2 by
   by_contra! h2
   exact ne (Prod.ext (by omega) (by omega)))),mul_zero]
omit [CharP K 2] in
lemma euler (R:K[X])(j:ℕ):(X*R.derivative).coeff j=R.coeff j*j:=by
 cases j with
 | zero=>simp
 | succ j=>rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
omit [CharP K 2] in
lemma euler_cap (R:K[X]):(X*R.derivative).natDegree<= R.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;rw[euler,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
lemma parity (f h Q:K[X][X])(w D H k a:ℕ)(d:Corner Q w D k a)(t:h.coeff 0≠0)(e:(h.coeff 0).natDegree=H)(s:∀j,h.coeff j≠0->(h.coeff j).natDegree+D*j<= H)(o:∀j,f.coeff j≠0->(f.coeff j).natDegree+D*j+1<= H+D)(v:(f.coeff 0).natDegree+1<= H+w)(n:f.coeff 1=(h.coeff 0).derivative)(m:flow f h Q=0):
  (a+H*k)%2=0:=by
 have x:(X*((h*dXBi Q).coeff k)).coeff (H+a)=
   (h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*a:=by
  rw[coeff_mul h (dXBi Q),Finset.mul_sum,finsetSum_coeff,
   Finset.sum_eq_single_of_mem (0,k) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))]
  .simp only[coeff_dXBi]
   rw[mul_left_comm,uAmx _ _ _ _ e.le ((euler_cap _).trans d.deg.le),
    euler,<-e,<-d.deg,coeff_natDegree,coeff_natDegree,mul_assoc]
  .intro i hi ne
   rw[Finset.HasAntidiagonal.mem_antidiagonal] at hi;rw[coeff_dXBi,mul_left_comm]
   by_cases p:h.coeff i.1=0
   .simp[p]
   by_cases r:Q.coeff i.2=0
   .simp[r]
   have g:i.2< k:=by
    by_contra! h2
    exact ne (Prod.ext (by omega) (by omega))
   have c:=s i.1 p;have l:=d.left i.2 g r;apply coeff_eq_zero_of_natDegree_lt;refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_left (euler_cap _) _) ?_);rw[<-hi,mul_add] at l;omega
 have y:(X*((f*Q.derivative).coeff k)).coeff (H+a)=
   (h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*H*k:=by
  cases k with
  | zero=>
   simp only[mul_coeff_zero,coeff_derivative,Nat.cast_zero,zero_add,mul_one,mul_zero]
   by_cases r:Q.coeff 1=0
   .simp[r]
   apply coeff_eq_zero_of_natDegree_lt;have l:=d.right 1 (by decide) r
   simp only[mul_zero,mul_one,add_zero] at l;refine natDegree_mul_le.trans_lt ?_;rw[natDegree_X];have b:=natDegree_mul_le (p:=f.coeff 0) (q:=Q.coeff 1);omega
  | succ k=>
   rw[coeff_mul f Q.derivative,Finset.mul_sum,finsetSum_coeff,
    Finset.sum_eq_single_of_mem (1,k) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm 1 k))]
   .simp only[n,coeff_derivative,<-Nat.cast_succ]
    rw[<-mul_assoc,<-mul_assoc,coeff_mul_natCast,
     uAmx _ _ _ _ ((euler_cap _).trans e.le) d.deg.le,
     euler,<-e,<-d.deg,coeff_natDegree,coeff_natDegree]
    ring
   .intro i hi ne
    rw[Finset.HasAntidiagonal.mem_antidiagonal] at hi;rw[coeff_derivative,<-Nat.cast_succ,<-mul_assoc,<-mul_assoc,coeff_mul_natCast]
    by_cases p:f.coeff i.1=0
    .simp[p]
    by_cases r:Q.coeff (i.2+1)=0
    .simp[r]
    suffices ((X*f.coeff i.1)*Q.coeff (i.2+1)).natDegree< H+a by
     rw[coeff_eq_zero_of_natDegree_lt this,zero_mul]
    refine natDegree_mul_le.trans_lt (lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _) ?_);rw[natDegree_X]
    by_cases z:i.1=0
    .rw[z]
     have l:=d.right (i.2+1) (by omega) r
     rw[show i.2=k+1 by omega,mul_add w _ 1,mul_one] at l
     rw[show i.2=k+1 by omega]
     omega
    have g:i.2+1< k+1:=by
     by_contra! h2
     exact ne (Prod.ext (by omega) (by omega))
    have c:=o i.1 p;have l:=d.left _ g r;rw[mul_add D i.2 1,mul_one,<-hi,mul_add] at l;omega
 have fin:=congrArg (fun F:K[X][X]=> (X*F.coeff k).coeff (H+a)) m
 simp only[flow,coeff_add,mul_add,x,y,coeff_zero,mul_zero] at fin
 have mul:(h.coeff 0).leadingCoeff*(Q.coeff k).leadingCoeff*((a+H*k:ℕ):K)=0:=by
  push_cast
  rw[mul_add,<-mul_assoc];exact fin
 exact Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff K 2 _).mp
  ((mul_eq_zero.mp mul).resolve_left (mul_ne_zero (leadingCoeff_ne_zero.mpr t)
   (leadingCoeff_ne_zero.mpr d.nz))))
end
section
omit [CharP K 2] in
lemma front (Q:K[X][X])(D:ℕ)(_nz:Q≠0)(a:ℕ-> Prop)(c:∃j,Q.coeff j≠0/\a j):
  ∃ k,Q.coeff k≠0/\a k /\
   (∀ j,Q.coeff j≠0-> a j->(Q.coeff j).natDegree+D*j<=(Q.coeff k).natDegree+D*k) /\
   (∀ j,j< k->Q.coeff j≠0-> a j->(Q.coeff j).natDegree+D*j<(Q.coeff k).natDegree+D*k):=by
 let S:=Q.support.filter a;let f (j:ℕ):=(Q.coeff j).natDegree+D*j
 have d:S.Nonempty:=by
  obtain ⟨j,h,g⟩:=c;exact ⟨j,Finset.mem_filter.mpr ⟨mem_support_iff.mpr h,g⟩⟩
 obtain ⟨j,hj,mj⟩:=Finset.exists_max_image S f d;have ex:∃l,l∈S/\f l=f j:=⟨j,hj,rfl⟩;let k:=Nat.find ex;have b:=Nat.find_spec ex;change k∈S/\f k=f j at b;obtain ⟨ks,kg⟩:=Finset.mem_filter.mp b.1;refine ⟨k,mem_support_iff.mp ks,kg,?_,?_⟩
 .intro l n g
  exact (mj l (Finset.mem_filter.mpr ⟨mem_support_iff.mpr n,g⟩)).trans b.2.ge
 .intro l lt n g
  have e:l∈S:=Finset.mem_filter.mpr ⟨mem_support_iff.mpr n,g⟩;exact lt_of_le_of_ne ((mj l e).trans b.2.ge) (fun eq=>Nat.find_min ex lt ⟨e,eq.trans b.2⟩)
def Cap (D B:ℕ)(Q:K[X][X]):Prop:=
 ∀ j,Q.coeff j≠0->(Q.coeff j).natDegree+D*j<= B
namespace Cap
omit [CharP K 2]
variable {D B E a:ℕ} {P Q:K[X][X]}
lemma weight (c:Cap D B Q):ubm Q D<= B:=by
 unfold ubm;apply Finset.sup_le;intro i hi;exact c i (mem_support_iff.mp hi)
lemma of_weight (h:ubm Q D<= B):Cap D B Q:=
 fun i hi=> (ukg Q D i hi).trans h
lemma at_coeff (c:Cap D B Q) {i j:ℕ}(h:(Q.coeff i).coeff j≠0):j+D*i<= B:=by
 have a:Q.coeff i≠0:=by intro he;simp[he] at h
 exact (Nat.add_le_add_right (le_natDegree_of_ne_zero h) _).trans (c i a)
lemma of_coeff (c:∀i j,(Q.coeff i).coeff j≠0-> j+D*i<= B):Cap D B Q:=by
 intro i hi;exact c i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
lemma mono (c:Cap D B Q)(h:B<= E):Cap D E Q:=fun i hi=>(c i hi).trans h
lemma zero:Cap D B (0:K[X][X]):=by simp[Cap]
lemma const (p:K[X])(h:p.natDegree<= B):Cap D B (C p):=by
 intro i hi
 by_cases z:i=0
 .simpa only [z,coeff_C_zero,mul_zero,add_zero] using h
 .exact (hi (by simp[coeff_C,z])).elim
lemma one:Cap D 0 (1:K[X][X]):=by simpa only [C_1] using (const (D:=D) (1:K[X]) (show (1:K[X]).natDegree<=0 by simp))
lemma mul (p:Cap D B P)(q:Cap D E Q):Cap D (B+E) (P*Q):=by
 by_cases h:P=0
 .rw[h,zero_mul];exact zero
 by_cases g:Q=0
 .rw[g,mul_zero];exact zero
 exact of_weight ((uAnX _ _ _ h g).trans (Nat.add_le_add p.weight q.weight))
lemma pow (p:Cap D B P)(m:ℕ):Cap D (m*B) (P^m):=by
 induction m with
 | zero=>rw[pow_zero,zero_mul];exact one
 | succ m ih=>rw[pow_succ,Nat.succ_mul];exact ih.mul p
lemma add (p:Cap D B P)(q:Cap D B Q):Cap D B (P+Q):=by
 apply of_coeff;intro i j h
 by_contra! hi
 have z:(P.coeff i).coeff j=0:=by by_contra hz;exact (not_le_of_gt hi) (p.at_coeff hz)
 have w:(Q.coeff i).coeff j=0:=by by_contra hz;exact (not_le_of_gt hi) (q.at_coeff hz)
 simp[z,w] at h
end Cap
omit [CharP K 2] in
lemma bad_corner (Q:K[X][X])(w e E:ℕ)(g:0< e)(b:¬Cap w E Q):
  ∃ k a,Corner Q w (w+e) k a/\E< a+w*k /\
   (∀ j,Q.coeff j≠0->E<(Q.coeff j).natDegree+w*j ->
    (Q.coeff j).natDegree+(w+e)*j<= a+(w+e)*k):=by
 have i:Q≠0:=by intro z;rw[z] at b;exact b Cap.zero
 unfold Cap at b
 push Not at b
 obtain ⟨k,kn,kg,m,l⟩:=front Q (w+e) i (fun j=>E<(Q.coeff j).natDegree+w*j) b
 refine ⟨k,_,⟨kn,rfl,?_,?_⟩,kg,m⟩
 .intro j h q
  by_cases c:E<(Q.coeff j).natDegree+w*j
  .exact l j h q c
  have f:=Nat.mul_le_mul_left e h.le;rw[add_mul,add_mul];omega
 .intro j h q
  by_cases c:E<(Q.coeff j).natDegree+w*j
  .have f:=Nat.mul_lt_mul_of_pos_left h g
   have d:=m j q c;rw[add_mul,add_mul] at d;omega
  omega
end
section
omit [CharP K 2]
lemma uCDp (h P:K[X][X])(H D j:ℕ)(d:h.coeff 0≠0)(a:(h.coeff 0).natDegree=H)(b:Cap D H h)(f:P.coeff j≠0)(l:∀i,i< j->P.coeff i≠0 ->
    (P.coeff i).natDegree+D*i<(P.coeff j).natDegree+D*j):
  ((h*P).coeff j).coeff (H+(P.coeff j).natDegree)≠0:=by
 rw[coeff_mul h P,finsetSum_coeff,Finset.sum_eq_single_of_mem (0,j) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))]
 .rw[uAmx _ _ _ _ a.le le_rfl,<-a,coeff_natDegree,coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr d) (leadingCoeff_ne_zero.mpr f)
 .intro i hi ne
  rw[Finset.HasAntidiagonal.mem_antidiagonal] at hi
  by_cases p:h.coeff i.1=0
  .simp[p]
  by_cases r:P.coeff i.2=0
  .simp[r]
  have e:i.2< j:=by
   by_contra! h2
   exact ne (Prod.ext (by omega) (by omega))
  have c:=b i.1 p;have q:=l i.2 e r;rw[show D*j=D*i.1+D*i.2 by rw[<-mul_add,hi]] at q
  exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
lemma uAu5 (h P Q R:K[X][X])(u:K[X])(w D H B k a:ℕ)(d:Corner Q w D k a)(hn:h.coeff 0≠0)(y:(h.coeff 0).natDegree=H)(o:Cap D H h)(un:u≠0)(g:C u*Q=h*P+R)(s:Cap D B R)(rb:B< u.natDegree+a+D*k):k<= P.natDegree:=by
 have n:((C u*Q).coeff k).coeff (u.natDegree+a)≠0:=by
  rw[coeff_C_mul,<-d.deg,coeff_mul_degree_add_degree];exact mul_ne_zero (leadingCoeff_ne_zero.mpr un) (leadingCoeff_ne_zero.mpr d.nz)
 have f:((h*P).coeff k).coeff (u.natDegree+a)≠0:=by
  have r:(R.coeff k).coeff (u.natDegree+a)=0:=by by_contra! nz;exact (not_le_of_gt rb) (s.at_coeff nz)
  rw[g,coeff_add,coeff_add,r,add_zero] at n;exact n
 have p:P≠0:=by intro z;simp[z] at f
 have x: ∃i,P.coeff i≠0/\True:=⟨P.natDegree,by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr p,trivial⟩
 obtain ⟨j,pj,_,m,l⟩:=front P D p (fun _=>True) x
 have c:Cap D ((P.coeff j).natDegree+D*j) P:=fun i h=>m i h trivial
 have b:=(o.mul c).at_coeff f
 have rn:(R.coeff j).coeff (H+(P.coeff j).natDegree)=0:=by
  by_contra! nz
  have v:=s.at_coeff nz;omega
 have t:=uCDp h P H D j hn y o pj (fun i r n=>l i r n trivial)
 have z:((C u*Q).coeff j).coeff (H+(P.coeff j).natDegree)≠0:=by
  rw[g,coeff_add,coeff_add,rn,add_zero];exact t
 rw[coeff_C_mul] at z;have q:Q.coeff j≠0:=by intro r;simp[r] at z
 have e:=(le_natDegree_of_ne_zero z).trans natDegree_mul_le
 by_contra! lo
 have r:=d.left j ((le_natDegree_of_ne_zero pj).trans_lt lo) q;omega
def Truncation (h Q:K[X][X])(D E e extra:ℕ):Prop:=
 ∀ L:ℕ,L<2200 -> ∃(u:K[X]) (P R:K[X][X]) (B:ℕ),u≠0 /\
  C u*Q=h^(2200-L)*P+R/\P.natDegree<=13537+extra+4*L /\
  Cap D B R/\B+(L+1)*e<= u.natDegree+E+24537*e
lemma tilt_index (h Q:K[X][X])(w e H E k a extra:ℕ)(c:0< e)(f:Corner Q w (w+e) k a)(m:h.coeff 0≠0)(l:(h.coeff 0).natDegree=H)(j:Cap (w+e) H h)(q:Truncation h Q (w+e) E e extra)(n:k<=22337)(cap:a+(w+e)*k<= E+24537*e):
  4*(a+w*k)<=4*E+(111685+extra-5*k)*e:=by
 let σ:=E+24537*e-(a+(w+e)*k);have r:k*e<=22337*e:=Nat.mul_le_mul_right _ n
 have t:σ+(a+w*k)+k*e=E+24537*e:=by
  dsimp only[σ];rw[add_mul,mul_comm e k] at cap ⊢;omega
 have s:k*e<=(13537+extra)*e+4*σ:=by
  by_cases big:2200*e<=σ
  .rw[add_mul]
   omega
  let L:=σ/e;have p:L<2200:=(Nat.div_lt_iff_lt_mul c).mpr (by omega)
  have em:L*e<=σ:=Nat.div_mul_le_self _ _;have el:σ<(L+1)*e:=(Nat.div_lt_iff_lt_mul c).mp (Nat.lt_succ_self _);obtain ⟨u,P,R,B,un,ea,pc,rc,rb⟩:=q L p;have d:(h^(2200-L)).coeff 0=(h.coeff 0)^(2200-L):=map_pow (constantCoeff:K[X][X]→+*K[X]) h _
  have i:(h^(2200-L)).coeff 0≠0:=by
   rw[d];exact pow_ne_zero _ m
  have g:((h^(2200-L)).coeff 0).natDegree=(2200-L)*H:=by
   rw[d,natDegree_pow,l]
  have b:B< u.natDegree+a+(w+e)*k:=by
   rw[add_mul,mul_comm e k];omega
  have o:=uAu5 _ _ Q _ u _ _ _ B _ _ f i g (j.pow _) un ea rc b;have z:=Nat.mul_le_mul_right e (o.trans pc);rw[add_mul,mul_assoc] at z;omega
 rw[Nat.sub_mul,show 5*k*e=5*(k*e) by ring,add_mul 111685,add_mul 13537] at *
 omega
end
section
structure Shift (f h:K[X][X])(D H e β:ℕ) where
 u:K[X]
 A:K[X][X]
 δ:K[X][X]
 un:u≠0
 eq:C u*f=δ+A*h
 ac:Cap D (u.natDegree+(D-1)) A
 dc:Cap D (u.natDegree+H+(D-1-e)) δ
 ad:A.natDegree<=1+β
 dd:δ.natDegree<=5+β
private def Part (h:K[X][X])(D s J B β L:ℕ)(Q:K[X][X]):Prop:=
 ∃P R:K[X][X],Q=h^(s-L)*P+R/\P.natDegree<= J+β*s+4*L/\Cap D B R
section
omit [CharP K 2]
private lemma emptyPart {h:K[X][X]} {D s J B β L:ℕ}:Part h D s J B β L 0:=
 ⟨0,0,by simp,by simp,Cap.zero⟩
private lemma sumPart {h:K[X][X]} {D s J B β L:ℕ}
  {I:Type} {S:Finset I} {f:I-> K[X][X]}(p:∀i∈S,Part h D s J B β L (f i)):Part h D s J B β L (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact emptyPart
 | @insert i S hn ih=>
  obtain ⟨P,R,eq,pd,rc⟩:=p i (Finset.mem_insert_self _ _);obtain ⟨P',R',eq',pd',rc'⟩:=ih (fun l hl=>p l (Finset.mem_insert_of_mem hl))
  refine ⟨P+P',R+R',?_,natDegree_add_le_of_degree_le pd pd',rc.add rc'⟩;rw[Finset.sum_insert hn,eq,eq',mul_add,add_add_add_comm]
private lemma castcap (D m:ℕ):Cap D 0 (m:K[X][X]):=by
 rw[<- C_eq_natCast];apply Cap.const;rw[<- C_eq_natCast,natDegree_C]
private lemma castdeg (m:ℕ):(m:K[X][X]).natDegree=0:=by rw[<- C_eq_natCast,natDegree_C]
private lemma lowDegree {g δ A h:K[X][X]} {u:K[X]} {s j l L J β n:ℕ}(a:g.natDegree+j<= J)(e:δ.natDegree<=5+β)(d:A.natDegree<=1+β)(f:h.natDegree<=4)(i:j<= s)(k:l<= j)(m:l<= L):
  (C u^(s-j)*g*δ^l*A^(j-l)*h^(L-l)*n).natDegree<= J+β*s+4*L:=by
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_);have c:(C u^(s-j)).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
 have b:(C u^(s-j)*g*δ^l*A^(j-l)).natDegree<=
   g.natDegree+l*(5+β)+(j-l)*(1+β):=by
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ d));refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_pow_le_of_le _ e));exact natDegree_mul_le.trans (by rw[c,zero_add])
 rw[castdeg,add_zero];refine (Nat.add_le_add b (natDegree_pow_le_of_le _ f)).trans ?_;have βb:=Nat.mul_le_mul_right β i
 zify [k,m] at a βb ⊢
 linarith only[a,βb]
private lemma highCost {W D B H U e s j l L:ℕ}(c:e<= D-1)(d:j<= s)(f:l<= j)(g:L< l)(a:B+j*(D-1)<= W):
  (s-j)*U+B+(l*(U+H+(D-1-e))+(j-l)*(U+(D-1)+H)+0)+(s-j)*H <=
   W+s*H+s*U-(L+1)*e:=by
 apply Nat.le_sub_of_add_le;have b:=Nat.mul_le_mul_right e g
 zify [d,f,c] at b a ⊢
 linarith only[b,a]
private lemma termPart {f h g:K[X][X]} {W D H e s j J β L:ℕ}(t:Shift f h D H e β)(k:Cap D H h)(v:h.natDegree<=4)(p:e<= D-1)(a:j<= s)(x:L<= s)(r:g.natDegree+j<= J)(b:∀i,g.coeff i≠0->(g.coeff i).natDegree+D*i+j*(D-1)<= W):
  Part h D s J (W+s*H+s*t.u.natDegree-(L+1)*e) β L (C (t.u^s)*(g*f^j*h^(s-j))):=by
 have n:C (t.u^s)*(g*f^j*h^(s-j))=C t.u^(s-j)*g*(t.δ+t.A*h)^j*h^(s-j):=by
  rw[map_pow,<-t.eq,mul_pow,show C t.u^s=C t.u^(s-j)*C t.u^j by rw[<-pow_add,Nat.sub_add_cancel a]]
  ring
 rw[n,add_pow,Finset.mul_sum,Finset.sum_mul]
 apply sumPart
 intro l hl
 have m:l<= j:=Nat.le_of_lt_succ (Finset.mem_range.mp hl)
 by_cases w:l<= L
 .refine ⟨C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*h^(L-l)*(j.choose l),0,?_,
    lowDegree r t.dd t.ad v a m w,Cap.zero⟩
  have o:h^(j-l)*h^(s-j)=h^(s-L)*h^(L-l):=by rw[<-pow_add,<-pow_add];congr 1;omega
  rw[mul_pow,add_zero]
  calc
   _=C t.u^(s-j)*g*t.δ^l*t.A^(j-l)*(h^(j-l)*h^(s-j))*(j.choose l):=by ring
   _=_:=by rw[o];ring
 .by_cases d:g=0
  .simp only[d,mul_zero,zero_mul];exact emptyPart
  have y:j*(D-1)<= W:=by
   have c:=b g.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr d)
   omega
  have q:Cap D (W-j*(D-1)) g:=fun i hi=>Nat.le_sub_of_add_le (b i hi)
  refine ⟨0,_,by rw[mul_zero,zero_add],by simp,?_⟩
  have z:=((((Cap.const t.u le_rfl).pow (s-j)).mul q).mul
   (((t.dc.pow l).mul ((t.ac.mul k).pow (j-l))).mul (castcap D (j.choose l)))).mul (k.pow (s-j))
  exact z.mono (highCost p a m (by omega) (by omega))
end
lemma truncate (F G:K[X][X][X])(W H e β:ℕ)(t:Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)(f:Cap (1048575+e) H (F.coeff 1))(g:(F.coeff 1).natDegree<=4)(d:wdeg (1048575+e) G<= W+24537*e)(c:totalDegree G<=13537):
  Truncation (F.coeff 1) (F.resultant G 1 2200) (1048575+e) (W+2200*H) e (β*2200):=by
 intro L l;let B:=W+24537*e+2200*H+2200*t.u.natDegree-(L+1)*e
 have p:Part (F.coeff 1) (1048575+e) 2200 13537 B β L
   (C (t.u^2200)*(F.resultant G 1 2200)):=by
  rw[unr,Finset.mul_sum];apply sumPart;intro j hj
  by_cases a:G.coeff j=0
  .simp only[a,zero_mul,mul_zero];exact emptyPart
  refine termPart t f g (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) l.le
   (u5n (upw.mp c) j a) ?_
  intro i hi;rw[mul_comm (1048575+e) i];exact (ug4 _ _ _).mp d j i _ (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi)
 obtain ⟨P,R,eq,pd,rc⟩:=p;refine ⟨t.u^2200,P,R,B,pow_ne_zero _ t.un,eq,pd,rc,?_⟩;have b:(L+1)*e<=2200*e:=Nat.mul_le_mul_right _ l;rw[natDegree_pow];unfold B;omega
end
section
open ul7
section
structure Roof (F:K[X][X][X])(H e β:ℕ):Prop where
 slope:F.natDegree<=1
 hn:(F.coeff 1).coeff 0≠0
 hd:((F.coeff 1).coeff 0).natDegree=H
 hc:Cap (1048575+e) H (F.coeff 1)
 hy:(F.coeff 1).natDegree<=4
 fc: ∀j,(F.coeff 0).coeff j≠0 ->
  ((F.coeff 0).coeff j).natDegree+(1048575+e)*j+1<= H+(1048575+e)
 f0:((F.coeff 0).coeff 0).natDegree+1<= H+1048575
 f1:(F.coeff 0).coeff 1=((F.coeff 1).coeff 0).derivative
 shift:Nonempty (Shift (F.coeff 0) (F.coeff 1) (1048575+e) H e β)
omit [CharP K 2] in
lemma Roof.fw {F:K[X][X][X]} {H e β:ℕ}(p:Roof F H e β):
  wdeg (1048575+e) F<= H+(1048575+e-1):=by
 apply (ug4 _ _ _).mpr;intro l j a n;have b:(F.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:F.coeff l≠0:=by intro z;simp[z] at b
 have h:=(le_natDegree_of_ne_zero k).trans p.slope;have t:=le_natDegree_of_ne_zero n;rw[mul_comm j]
 interval_cases l
 .have c:=p.fc j b
  omega
 .have c:=p.hc j b
  omega
omit [CharP K 2] in
lemma raising (G:K[X][X][X])(W e:ℕ)(g:wdeg 1048575 G<= W+11000*e)(f:totalDegree G<=13537):
  wdeg (1048575+e) G<= W+24537*e:=by
 apply (ug4 _ _ _).mpr;intro l j a n;have c:(G.coeff l).coeff j≠0:=by intro z;simp[z] at n
 have k:G.coeff l≠0:=by intro z;simp[z] at c
 have d:=(Nat.add_le_add_right (le_natDegree_of_ne_zero c) _).trans
  (u5n (upw.mp f) l k)
 have w:=(ug4 _ _ _).mp g l j a n;have b:=Nat.mul_le_mul_right e d;rw[add_mul] at b;rw[show 1048575+e-1=1048575-1+e by omega,mul_add,mul_add]
 have base:a+j*1048575+l*1048574<= W+11000*e:=w;clear*-base b;rw[show (1048575-1:ℕ)=1048574 by decide]
 have h:=Nat.add_le_add base b;rw[add_assoc W,<-add_mul 11000] at h
 convert h using 1
 ac_rfl
private lemma uAam (F:K[X][X][X])(R:K[X][X])(W H e β:ℕ)(q:1048575*22337<= W+2200*H)(d:0< e)(p:Roof F H e β)(i:Cap 1048575 (W+2200*H+11000*e) R)(m:R.natDegree<=22337)(f:flow (F.coeff 0) (F.coeff 1) R=0)(z:∀k:Fin 22338,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0)(g:Cap (1048575+e) (W+2200*H+24537*e) R)(o:Truncation (F.coeff 1) R (1048575+e) (W+2200*H) e (β*2200)):
  Cap 1048575 (W+2200*H) R:=by
 by_contra bad
 obtain ⟨k,a,c,n,_⟩:=bad_corner R _ _ _ d bad;have l:=(le_natDegree_of_ne_zero c.nz).trans m;have cap:=i k c.nz;have b:=g k c.nz;rw[c.deg] at cap b;have h:=parity _ _ R _ _ _ _ _ c p.hn p.hd p.hc p.fc p.f0 p.f1 f;have top:=tilt_index _ R _ _ _ _ _ _ _ d c p.hn p.hd p.hc o l b;obtain ⟨j,eq⟩:=index_mem e (β*2200) (W+2200*H) H k a (by omega) n h cap (fun _=>top)
 have zz:(R.coeff k).coeff (index (W+2200*H) H k j)=0:=z ⟨k,by omega⟩ j
 rw[eq,<-c.deg,coeff_natDegree] at zz;exact leadingCoeff_ne_zero.mpr c.nz zz
lemma label_clip (F G:K[X][X][X])(W H e β:ℕ)(l:1048575*22337<= W+2200*H)(h:0< e)(p:Roof F H e β)(R:K[X][X])(a:R=F.resultant G 1 2200)(i:wdeg 1048575 G<= W+11000*e)(b:totalDegree G<=13537)(g:Cap 1048575 (W+2200*H+11000*e) R)(m:R.natDegree<=22337)(c:flow (F.coeff 0) (F.coeff 1) R=0)(z:∀k:Fin 22338,∀j:Fin (height e (β*2200) k),(R.coeff k).coeff
   (index (W+2200*H) H k j)=0):
  Cap 1048575 (W+2200*H) R:=by
 have w:=raising G W e i b
 have f:Cap (1048575+e) (W+2200*H+24537*e) R:=by
  apply Cap.of_weight;have d:=uu4 F G (1048575+e) _ _ 1 2200 p.fw w (by omega)
  rw[one_mul,one_mul,Nat.add_sub_cancel] at d;rw[a];omega
 obtain ⟨t⟩:=p.shift;refine uAam F R W H e β l h p g m c z f ?_;rw[a];exact truncate F G W H e β t p.hc p.hy w b
end
section
def many (F:ContactPoly (Polynomial K))(H e β top:ℕ):Prop:=
 e=0\/∃S:Finset K,top< S.card/\∀z∈S,Roof (ubu F z) H e β
def check (E H e β top:ℕ):Tri K →ₗ[K] (Rows e (β*2200) top-> K) where
 toFun Q r:=((Q.coeff r.1.1).coeff (index E H r.1.1 r.1.2)).coeff r.2
 map_add' _ _:=by funext r;simp
 map_smul' _ _:=by funext r;simp only[AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply,Pi.smul_apply]
section
lemma row_zero (Q:Tri K)(E H e β top:ℕ)(test:check E H e β top Q=0)(zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)(z:K)(k:Fin 22338)(j:Fin (height e (β*2200) k)):
  ((specialize Q z).coeff k).coeff (index E H k j)=0:=by
 let i:=index E H k j
 have t:(Q.coeff k).coeff i=0:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro l;rw[coeff_zero]
  by_cases h:l<= top
  .exact congrFun test (⟨k,j⟩,⟨l,by omega⟩)
  exact coeff_eq_zero_of_natDegree_lt ((zz _ _).trans_lt (by omega))
 rw[spec_coeff,coeff_map,t,map_zero]
lemma cap_global (Q:Tri K)(S:Finset K)(w E top:ℕ)(a:top< S.card)(zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)(c:∀z∈S,Cap w E (specialize Q z)):
  ubm Q w<= E:=by
 unfold ubm;apply Finset.sup_le;intro k hk;let j:=(Q.coeff k).natDegree
 by_contra! h
 have n:(Q.coeff k).coeff j≠0:=leadingCoeff_ne_zero.mpr (mem_support_iff.mp hk);apply n;apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Subtype.val_injective:Function.Injective (fun z:S=> (z:K)))
 .intro z
  by_contra! nz
  have e:((specialize Q z).coeff k).coeff j≠0:=by rw[spec_coeff,coeff_map,coe_evalRingHom];exact nz
  exact (not_le_of_gt h) ((c z z.property).at_coeff e)
 .rw[Fintype.card_coe]
  exact (zz _ _).trans_lt a
lemma spec_cap (Q:Tri K)(z:K)(w E:ℕ)(cap:ubm Q w<= E):Cap w E (specialize Q z):=by
 intro k h;rw[spec_coeff] at h ⊢;have n:Q.coeff k≠0:=by intro he;rw[he,Polynomial.map_zero] at h;exact h rfl
 exact (Nat.add_le_add_right natDegree_map_le _).trans ((ukg Q w k n).trans cap)
omit [CharP K 2] in
lemma spec_total (G:ContactPoly (Polynomial K))(z:K)(J:ℕ)(c:totalDegree G<= J):totalDegree (ubu G z)<= J:=by
 apply upw.mpr;intro k j h;simp[ubu,coeff_map,(upw.mp c) k j h]
end
lemma clipRaw (F G:ContactPoly (Polynomial K))(W H e β top:ℕ)(r:1048575*22337<= W+2200*H)(m:many F H e β top)(q:F.natDegree<=1)(j:contactDeriv F=0)(n:G.natDegree<=2200)(l:contactDeriv G=0)(p:wdeg 1048575 G<= W+11000*e)(o:totalDegree G<=13537)(Q:Tri K)(h:Q=F.resultant G 1 2200)(s:Q.natDegree<=22337)(zz:∀k i,((Q.coeff k).coeff i).natDegree<= top)(d:ubm Q 1048575<= W+2200*H+11000*e)(test:check (W+2200*H) H e β top Q=0):
  ubm Q 1048575<= W+2200*H:=by
 by_cases a:e=0
 .simpa only [a,mul_zero,add_zero] using d
 obtain ⟨S,sz,g⟩:=m.resolve_left a;refine cap_global Q S _ _ _ sz zz ?_;intro z hz;have t:=row_zero Q _ _ _ _ _ test zz z;have c:=spec_cap Q z _ _ d;have b:(specialize Q z).natDegree<=22337:=natDegree_map_le.trans s;have f:=spec_flow F G 2200 q n j l (by decide) z
 rw[<-h] at f
 exact label_clip (ubu F z) (ubu G z) W H e β r (by omega) (g z hz)
  (specialize Q z) (by rw[h,spec_res])
  (urK.uzR _ _ _ p z) (spec_total G z _ o) c b f t
end
section
def Ready (F:ContactPoly (Polynomial K))(S:Finset K)(H e β:ℕ):Prop:=
 ∀z∈S,0< e->Roof (ubu F z) H e β
omit [CharP K 2] in
lemma Ready.many {F:ContactPoly (Polynomial K)} {S:Finset K} {H e β top:ℕ}(r:Ready F S H e β)(a:top< S.card):many F H e β top:=by
 by_cases z:e=0
 .exact .inl z
 exact .inr ⟨S,a,fun i hi=>r i hi (by omega)⟩
omit [CharP K 2] in
lemma cap_eval (Q:K[X][X])(P:K[X])(w E:ℕ)(a:P.natDegree<= w)(c:Cap w E Q):(Q.eval P).natDegree<= E:=by
 apply ucD.u7G _ _ _ _ a;intro i hi;rw[mul_comm i];exact c i hi
omit [CharP K 2] in
lemma eval_lead (h:K[X][X])(P:K[X])(w H e:ℕ)(d:P.natDegree<= w)(f:0< e)(k:h.coeff 0≠0)(i:(h.coeff 0).natDegree=H)(c:Cap (w+e) H h):
  h.eval P≠0/\(h.eval P).natDegree=H:=by
 have a:(h.eval P).coeff H≠0:=by
  have ev:h.eval P=∑ j∈Finset.range (h.natDegree+1),h.coeff j*P^j:=by
   unfold Polynomial.eval;simpa only [RingHom.id_apply] using h.eval₂_eq_sum_range' (RingHom.id K[X]) (Nat.lt_succ_self h.natDegree) P
  rw[ev,finsetSum_coeff,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  .rw[pow_zero,mul_one,<-i,coeff_natDegree];exact leadingCoeff_ne_zero.mpr k
  .intro j _ jn
   by_cases z:h.coeff j=0
   .simp[z]
   have b:=c j z;have g:0< e*j:=Nat.mul_pos f (by omega)
   rw[add_mul,mul_comm w j] at b
   exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
    ((Nat.add_le_add_left (natDegree_pow_le_of_le j d) _).trans_lt (by omega)))
 exact ⟨fun z=>a (by rw[z,coeff_zero]),le_antisymm
  (cap_eval h P _ _ (d.trans (Nat.le_add_right w e)) c) (le_natDegree_of_ne_zero a)⟩
lemma clipLoad (F G:ContactPoly (Polynomial K))(S:Finset K)(W H e β:ℕ)(r:Ready F S H e β)(i:G.natDegree<=2200)(f:wdeg 1048575 G<= W+11000*e)(wc:ubm (F.resultant G 1 2200) 1048575<= W+2200*H)(z:K)(j:z∈S)(P:K[X])(a:P.natDegree<=1048575)(h:evalContact (ubu F z) P=0):
  (evalContact (ubu G z) P).natDegree<= W:=by
 by_cases g:e=0
 .rw[g,mul_zero,add_zero] at f
  exact uy6 _ _ (by decide) _ _ a
   (urK.uzR _ _ _ f z)
 have b:0< e:=by omega
 have p:=r z j b;have c:=spec_cap _ z _ _ wc;rw[spec_res] at c;have d:=cap_eval _ _ _ _ a c;obtain ⟨hn,hd⟩:=eval_lead _ _ _ _ _ a b p.hn p.hd p.hc
 by_cases n:evalContact (ubu G z) P=0
 .rw[n,natDegree_zero];exact Nat.zero_le _
 rw[uzM (ubu F z) (ubu G z) P 2200 p.slope (natDegree_map_le.trans i) h,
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
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
open ul7 umc BCHKSSubstitutionVanish uht
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι-> K[X]} {k:ι->ℕ} {U:Finset ι}
  {S:Finset K} {P:K-> K[X]} {t:K[X]} {H:ℕ}
open uf8
namespace FixedData
variable (p:FixedData F x y k U S P t H)
set_option maxHeartbeats 2000000 in
lemma uBOt [Fintype K] {E:Type}(w W WF s q T J d b e β:ℕ)(bonus:K->ℕ)(h:ℕ)(R:Finset ι)(ad:Travel E F x y R S P t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)(hw:1< w)(n:F.natDegree<=1)(a:contactDeriv F=0)(v:wdeg w F<= WF)(ac:w-1<= WF)(hy:∀i,(y i).natDegree<= q)(f:mixed q F<= H)(aa:T+s*H+H< Fintype.card K)(tr:t.natDegree< Fintype.card K)(ab:T+s*H+(J+4*s)*H< S.card)(qh:q<= H)(sj:s<= J)(z:s%2=0)(ww:w=1048575)(ss:s=2200)(jj:J=13537)(lo:w*(J+4*s)<= W+s*(WF-(w-1)))(r:Ready F S (WF-(w-1)) e β):
  ∃A:Global K w (W+11000*e) s q T →ₗ[K] (Rows e (β*2200) (T+s*H)⊕E⊕p.Charge s J (T+s*H) d b-> K),
   ∀u:Global K w (W+11000*e) s q T,totalDegree (source q T u)<= J ->
   F.resultant (source q T u) 1 s≠0->(F.resultant (source q T u) 1 s).natDegree<= J+4*s ->
   (∀i∈R,OrdGE (F.resultant (source q T u) 1 s) (x i) (y i) h) ->
   A u=0->FixedPrize F (source q T u) x y k U S P t s d b/\Moved x S P t bonus F (source q T u) /\
    ubm (F.resultant (source q T u) 1 s) w<= W+s*(WF-(w-1)):=by
 obtain ⟨av,lv⟩:=ad;obtain ⟨at₁,lt⟩:=p.gate s J (T+s*H) d b q n a hy f aa tr ab qh sj z
 let c:Tri K →ₗ[K] (Rows e (β*2200) (T+s*H)-> K):=
  check (W+s*(WF-(w-1))) (WF-(w-1)) e β (T+s*H)
 refine ⟨(stack c (stack av at₁)).comp (raw F w (W+11000*e) s q T),?_⟩;intro u td qn qd ord tests;let G:=source q T u;let Q:=F.resultant G 1 s;obtain ⟨tc,tx⟩:=stack_zero c (stack av at₁) Q tests;obtain ⟨tv,tt⟩:=stack_zero av at₁ Q tx;obtain ⟨dg,gs,gw,gz⟩:=unI (show 0< w by omega) u
 have o:=ubo.uv9 F G q H T s f gz
 have zz (i j:ℕ):((Q.coeff i).coeff j).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro l hl
  by_contra hn
  have hh:=o j i l hn;simp only[zero_mul,zero_add,one_mul] at hh;omega
 have h:ubm Q w<= W+s*(WF-(w-1)):=by
  have ae:ubm Q w<= W+s*(WF-(w-1))+11000*e:=by
   rw[add_right_comm];simpa only [one_mul] using uu4 F G w WF (W+11000*e) 1 s v gw (by simpa using ac)
  have m:=r.many (top:=T+s*H) (by omega)
  subst w s J;exact clipRaw F G W (WF-(1048575-1)) e β (T+2200*H) lo m n a gs dg gw td Q rfl qd zz ae tc
 refine ⟨lt G gs dg td Q rfl qn qd zz o tt,lv G gs dg Q rfl qd zz ?_ ord tv,h⟩;intro j
 by_cases g:Q.coeff j=0
 .simp[g]
 exact Nat.le_sub_of_add_le ((ukg Q w j g).trans h)
end FixedData
end
end
section
open ucK uck ucz ubo ujb
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open uda ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type} [Fintype I] [DecidableEq I] [Fintype R]
lemma uAru {w W WF s q T H J d d1 e β:ℕ} {bonus:K->ℕ}(hw:1< w)(hs:1<= s)(x:I↪K)(y:I-> K[X])(c:R-> I)(f:Finset I)(depth:ℕ)(k m b:I->ℕ)(o:R->ℕ)(ar: ∀ i∈f,∃ r,c r=i/\o r=depth)(an: ∀ i,b i≠0 ->
   ∃ r:R,c r=i/\o r=b i)(fc:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(ac:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<= H)(ay:Irreducible F)(aa:F.natDegree=1)(ai:contactDeriv F=0)(_fweight:wdeg w F<= WF)(_hwf:w-1<= WF)(quartic:(F.coeff 1).natDegree=4)(ap: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))(ae: ∀ r,k (c r)=2)(ag: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(u:Global K w (W+11000*e) s q T)(v:Aux K m k s 1 q T H)(ad:resultant F (source q T u) 1 s≠0)(ab:(resultant F (source q T u) 1 s).natDegree<= J+4*s)(ak: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))(aj: ∀ r,∀ l< o r,∀ j,2*m (c r)+3*s<=2*l+j->j<= J+4*s ->
   ((ubo.phi F (x (c r)) (y (c r)) u).coeff j).coeff (2*l)=0)(U:Finset I)(S:Finset K)(g:K-> K[X])(t:K[X])(p:FixedData F x y k U S g t H)(ww:w=1048575)(ss:s=2200)(r:Ready F S (WF-(w-1)) e β)(az:(∀i,OrdGE (resultant F (source q T u) 1 s) (x i) (y i) (resultantOrder (m i) (k i) s)) ->
    FixedPrize F (source q T u) x y k U S g t s d d1/\Moved x S g t bonus F (source q T u) /\
    ubm (F.resultant (source q T u) 1 s) w<= W+s*(WF-(w-1))):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*f.card<= W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<=
    lineOrd Q' (x i) (y i)+(if i∈f then 2*depth else 0)) /\
   ∀ z∉excluded,z∈S -> ∀ (fits:Finset I),(g z).natDegree<= w->evalContact (ubu F z) (g z)=0 ->
    (∀ i,i∈fits↔(g z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0→i∈fits->(uht.fibre F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈fits then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q' z (g z)=0:=by
 classical
 let G:=source q T u;let Q:=resultant F G 1 s;have ah:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI ah u;have au:F.coeff 1≠0:=by rw[<-aa,coeff_natDegree];exact leadingCoeff_ne_zero.mpr ay.ne_zero
 have af (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _;rw[ac]
  have p:=u2Y ah hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (ac ▸ au) (ap i) (ak i)
  simpa only [G,source,resultantOrder] using p
 obtain ⟨fp,mv,wc⟩:=az af
 have am (r:R):OrdGE Q (x (c r)) (y (c r)) (2*m (c r)+3*s):=by
  simpa only [resultantOrder,ae r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using af (c r)
 have loc (i:I) (hi:i∈f):
   C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=ar i hi;rw[<-hr,<-hb]
  apply ut1.u5O F G (x (c r)) (y (c r)) (m (c r)) (o r) s J
   aa.le Gs ai Gi _ ab (am r) (aj r)
  rintro ⟨a,h⟩;exact ag r (by simp[evalXAt,h])
 have aq (r:R):C ((X:(Polynomial K)[X])-C (C (x (c r))))^(2*o r)∣Q:=by
  apply ut1.u5O F G (x (c r)) (y (c r)) (m (c r)) (o r) s J
   aa.le Gs ai Gi _ ab (am r) (aj r)
  rintro ⟨a,h⟩;exact ag r (by simp[evalXAt,h])
 have al (r:R):ordinateHom (x (c r)) (y (c r)) (F.coeff 1)=
   monomial 4 (und.quartic F (x (c r))):=by
  have h:=ap (c r);rw[ae r] at h
  simpa only [und.top F _ _ quartic.le] using
   u9P.form ah (x (c r)) (y (c r)) fc F ac h aa ai quartic.le
 obtain ⟨excluded,count,safe⟩:=u1O.excluded F q H height
  (fun r:R=> x (c r)) Finset.univ
  (fun r _=> u1O.uAVn F _ _ (ag r) (al r))
 have aw (j a:ℕ):((Q.coeff j).coeff a).natDegree<= T+s*H:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro n hn
  by_contra ne
  have h:=ubo.uv9 F G q H T s height Gz a j n ne;simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul] at h;omega
 have loss:excluded.card<= Fintype.card R*H:=by simpa only [Finset.card_univ] using count
 obtain ⟨Q',qn,eq⟩:=factored x f depth Q ad loc;have ln:=loc_ne x f depth
 have qp:Q'.natDegree<= J+4*s:=by
  change Q.natDegree<= J+4*s at ab;rw[eq,natDegree_mul ln qn] at ab;omega
 have weight:ubm Q' w+2*depth*f.card<= W+s*(WF-(w-1)):=by
  have h:ubm Q w<= W+s*(WF-(w-1)):=wc;rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h;exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' ad eq _ aw,weight,?_,?_⟩
 .intro i fhn
  have hr:=uAWp x f depth i (y i) Q Q' qn eq
  have ho:bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i):=by
   apply (ordGE_iff ad _ _ _).mp;exact p.line s d d1 G fp i (m i) fhn (af i)
  omega
 .intro z hz zS fits pd onF agree unitfit load
  let P:=g z;let n (i:I):=if i∈fits then 2*m i else 2*b i
  have ax (i:I):(X-C (x i))^(n i)∣evalContact (ubu G z) P:=by
   by_cases h:i∈fits
   .rw[show n i=2*m i by simp only[n,ite_eq_left h]]
    exact urK.fitted (x i) (y i) z P fc (decode (width q T) u)
     (multiplier (decode (localWidth q (T-H)) (v i))) (m i) (ak i) (ac ▸ onF) ((agree i).mp h)
   simp only[n,ite_eq_right h]
   by_cases b0:b i=0
   .simp[b0]
   obtain ⟨r,hr,dR⟩:=an i b0;have hh: ¬P.eval (x i)=(y i).eval z:=fun eq=> h ((agree i).mpr eq)
   have dep:o r=b (c r):=dR.trans (congrArg b hr).symm;rw[<-hr,<-dep]
   exact und.uAWl F G (x (c r)) (y (c r)) z P s (o r)
    aa.le Gs onF (al r) (safe z hz r (Finset.mem_univ _)) (hr.symm ▸ hh) (aq r)
  have dG:(evalContact (ubu G z) P).natDegree<= W:=by
   subst w s;exact clipLoad F G S W (WF-(1048575-1)) e β r Gs Gw wc z zS P pd onF
  have av (i:I) (hk:k i=0):b i=0:=by
   by_contra hb
   obtain ⟨r,hr,_⟩:=an i hb;have h:=ae r;rw[hr,hk] at h;contradiction
  have vanish:=p.vanish s d d1 W bonus G fp mv z zS onF fits m b agree unitfit av ax dG load
  have ao:BCHKSSubstitutionVanish.triEval Q z P=0:=
   uxP F G 1 s aa.le Gs (by omega) z P onF vanish
  rw[eq,uiw.u89] at ao;exact (mul_eq_zero.mp ao).resolve_left (curve_ne x f depth z P)
