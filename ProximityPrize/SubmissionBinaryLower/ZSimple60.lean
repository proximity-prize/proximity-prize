import ProximityPrize.SubmissionBinaryLower.Narrow62

set_option Elab.async false
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
section
theorem der_order48 (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1≤p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 ·omega
 ·have hdvd:(Polynomial.X-Polynomial.C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases hdvd with ⟨q,hq⟩
  have hpow:(Polynomial.X-Polynomial.C x)^k=(Polynomial.X-Polynomial.C x)^(k-1)*(Polynomial.X-Polynomial.C x):=by
   conv_lhs=> rw[← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have hderiv:(Polynomial.X-Polynomial.C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine ⟨C (k:F)*(Polynomial.X-Polynomial.C x).derivative*q, ?_⟩
    ring
   ·rw[hpow]
    exact ⟨(Polynomial.X-Polynomial.C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv
theorem twice_der47 (P:F[X]):P.derivative.derivative=0:=by
 have hddP:P.derivative.derivative=0:=by
  ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
  have hmul:((n:F)+1)*((n:F)+1+1)=0:=by
   have h2F:(2:F)=0:=CharTwo.two_eq_zero
   by_cases hev:n % 2=0
   ·have:((n+2:ℕ):F)=0:=by
     have hdiv:n+2=2*((n+2)/2):=by omega
     calc
      ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
    rw[hrew,this,mul_zero]
   ·have:((n+1:ℕ):F)=0:=by
     have hdiv:n+1=2*((n+1)/2):=by omega
     calc
      ((n+1:ℕ):F)=((2*((n+1)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+1)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
    rw[hrew,this,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*(((n:F)+1)*((n:F)+1+1)):=by push_cast;ring
   _=0:=by rw[hmul,mul_zero]
 exact hddP
end
section
theorem derivative_odd60 (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
abbrev Split60 (S:Source F) (η:BF64 →+* F) (p:F[X]):=
 Frame S 256 8192 (linear η high6) (linear η low6) p
theorem reversed60 (f:Split60 S η p) (k:ℕ)
  (sm:k< S.J.natDegree) (gap:S.J.natDegree+k< S.U.natDegree)
  (w:Bool × Bool × Fin (k+1)→F) (hn:w≠0):
  (∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0:=by
 let u:Bool × Bool × Fin (k+1)→F:=fun z=> w (z.2.1,z.1,z.2.2)
 have un:u≠0:=by
  intro z
  apply hn
  funext ⟨i,j,t⟩
  exact congrFun z (j,i,t)
 have ind:=square_independent k f.un f.jn f.redU f.red (by rw[f.jd];omega) sm gap u un
 have eq:(∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i) =
   ∑ i,C (u i)*square S.U (S.e^S.ℓ) S.J S.e k i:=by
  simp only[Fintype.sum_prod_type]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  unfold u square
  ring
 rw[eq]
 exact ind
theorem make_split60 (η:BF64 →+* F) (u v M:F[X])
  (un:u≠0) (vn:v≠0) (red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+8192)
  (eq:M=linear η low6+(linear η high6)^(2^8)):
  ∃ (S:Source F) (p:F[X]),Split60 S η p∧S.J=u∧S.e=v ∧
   S.U=M*v^(2^8)+u^(2^8):=by
 let Lp:=linear η low6
 let Hp:=linear η high6
 let p:=u+Hp*v
 let U:=M*v^(2^8)+u^(2^8)
 let S:Source F:=⟨v,u,U,2^8⟩
 have ej:u=Hp*v+p:=by
  unfold p
  linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
 have eu:U=Lp*v^(2^8)+p^(2^8):=by
  unfold U p
  rw[eq,add_pow_char_pow _ _ 2,mul_pow]
  unfold Lp Hp
  ring
 have dt:Lp.natDegree=128:=linear_degree η low6 7 (by decide) (by decide +kernel)
 have ln:Lp≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (256*v.natDegree+128) (256*p.natDegree):=by
  have d1:(Lp*v^(2^8)).natDegree=256*v.natDegree+128:=by
   rw[natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
   rfl
  have d2:(p^(2^8)).natDegree=256*p.natDegree:=natDegree_pow _ _
  rw[eu]
  rcases lt_or_gt_of_ne (show (Lp*v^(2^8)).natDegree≠(p^(2^8)).natDegree by omega) with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
  ·rw[natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
 have nz:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have cop:IsCoprime U (v^(2^8)):=by
  have r:IsCoprime (u^(2^8)) (v^(2^8)):=red.pow
  obtain ⟨a,b,t⟩:=r
  refine ⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact ⟨S,p,⟨rfl,⟨8,rfl⟩,un,vn,nz,red,cop,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
theorem make_jet60 [IsAlgClosed F] (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (dn:D≠0) (jn:J≠0)
  (mn:M≠0) (nn:μ≠0)
  (small:B.natDegree≤317000)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0):
  ∃ (S:Source F) (p g:F[X]),Split60 S η p∧g≠0 ∧
   J=g*S.J^(2^8)∧D=g*S.e^(2^8)∧S.U.natDegree+g.natDegree=B.natDegree:=by
 obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩:=pair_frob J D jn dn 8 zero
 have lo:(C μ*B).natDegree<(M*D).natDegree:=by
  rw[natDegree_C_mul nn,natDegree_mul mn dn,deg];omega
 have sz:u.natDegree=v.natDegree+8192:=by
  have deg':J.natDegree=(M*D).natDegree:=by
   rw[id,natDegree_add_eq_left_of_natDegree_lt lo]
  rw[natDegree_mul mn dn,hj,hd,natDegree_mul gn (pow_ne_zero _ un),
   natDegree_mul gn (pow_ne_zero _ vn),natDegree_pow,natDegree_pow,deg] at deg'
  norm_num at deg'
  omega
 obtain ⟨S,p,f,us,vs,hu⟩:=make_split60 η u v M un vn cop sz eq
 have src:S.U*g=C μ*B:=by
  rw[hu]
  rw[hj,hd] at id
  linear_combination id+M*(g*v^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have degs:=congrArg natDegree src
 rw[natDegree_mul f.un gn,natDegree_C_mul nn] at degs
 exact ⟨S,p,g,f,gn,by rw[us,hj],by rw[vs,hd],degs⟩
private theorem cut60aux (f:Split60 S η p) {R:Finset F} (rt:Joint S R)
  (c:ℕ) (b:S.e.natDegree+max S.e.natDegree p.natDegree≤c)
  (gap:S.J.natDegree+3*c<S.U.natDegree) (sm:3*c<S.J.natDegree):
  3*R.card≤S.J.natDegree+3*c+S.U.natDegree:=by
 obtain ⟨pj,pe,pu,pv⟩:=f.pack b
 have d:=f.top
 have a:=new_square_cut S c (3*c) ((S.J.natDegree+3*c+S.U.natDegree)/3) pj pe pu pv
  (by rw[f.jd];omega) (by rw[natDegree_pow,f.len];omega) (reversed60 f _ sm gap)
  (by rw[f.len];decide) (by omega) (by omega)
 have high:=cut_card a rt
 omega
theorem finish_joint60 [PerfectRing F 2] (f:Split60 S η p) {R:Finset F} (rt:Joint S R):
  3*R.card≤7180+S.U.natDegree:=
 Narrow61.finish_joint61 η f rt
def JointPrice62 (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:Split60 S η p) {R:Finset L},
   Joint S R → 8192<S.U.natDegree → 3*R.card≤4550+S.U.natDegree
theorem jointPrice62 (L:Type) [Field L] [CharP L 2] [IsAlgClosed L] : JointPrice62 L := by
 intro S η p f R rt _
 exact Narrow62.finish_joint62 η f rt
theorem finish_jet60 [IsAlgClosed F] (price:JointPrice62 F) (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
  (h:ℕ) (s R:Finset F)
  (triples exc:Finset F) (sep:Disjoint s exc) (dis:Disjoint (s ∪ exc) triples)
  (outside:Finset F) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4: ∀ x∈outside,4≤B.rootMultiplicity x)
  (bn:B≠0) (derB:D=B.derivative) (hit3: ∀ x∈triples,16≤ B.rootMultiplicity x)
  (bd:B.natDegree≤ s.card+h)
  (small:s.card+h ≤317000)
  (der:D.derivative=0)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0)
  (hit: ∀ x∈R,M.eval x=0∧B.eval x=0∧D.eval x≠0)
  (dirty: ∀ x∈s,x∉R→4≤B.rootMultiplicity x)
  (first: ∀ x∈s ∪ exc,x∉R→B.eval x=0∧D.eval x=0):
  R.card=0 ∨
   2*s.card+2*exc.card+16*triples.card+4*outside.card≤4550+h:=by
 by_cases empty:R.card=0
 ·omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
 have dn:D≠0:=by intro n;apply (hit _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=make_jet60 η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
 have joint:Joint S R:=by
  intro y hy
  obtain ⟨m,b,d⟩:=hit y hy
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at der
  exact (mul_eq_zero.mp der).resolve_right ep
 have lost (y:F) (hy:y∈(s ∪ exc) \ R):0< g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy
  obtain ⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have lost2 (y:F) (hy:y∈(s ∪ exc) \ R):2≤ g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (lost y hy)
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have deep (y:F) (k:ℕ) (hy:k+1≤B.rootMultiplicity y):k≤g.rootMultiplicity y:=by
  have lowD:k≤D.rootMultiplicity y:=by
   rw[derB]
   have d':=der_order48 B y (by rwa [← derB])
   omega
  have lowJ:k≤J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp lowD) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [← hd]),ed] at lowD
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [← hj]),ed] at lowJ
   omega
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have even60 (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (derivative_odd60 g y gn (by omega)).1 gd
 have highloss (y:F) (hy:y∈triples):16≤g.rootMultiplicity y:=by
  have r:=deep y 15 (hit3 y hy)
  have:=even60 y
  omega
 have awayloss (y:F) (hy:y∈outside):4≤g.rootMultiplicity y:=by
  have r:=deep y 3 (hit4 y hy)
  have:=even60 y
  omega
 have plus (y:F) (hy:y∈(s ∪ exc) \ R):
   2+(if y∈s then 2 else 0)≤g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=deep y 3 (dirty y hh (Finset.mem_sdiff.mp hy).2)
   have:=even60 y
   omega
  next=>exact lost2 y hy
 have dis3:Disjoint ((s ∪ exc) \ R) triples:=
  Finset.disjoint_left.mpr fun _ hy ht=> Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
 have dis4:Disjoint (((s ∪ exc) \ R) ∪ triples) outside:=
  Disjoint.mono_left (Finset.union_subset_union (Finset.sdiff_subset) (Finset.Subset.refl _)) away
 have total:=sum_multiplicities_le_degree g ((((s ∪ exc) \ R) ∪ triples) ∪ outside)
 rw[Finset.sum_union dis4,Finset.sum_union dis3] at total
 have inter:=Finset.card_le_card (show R ∩ (s ∪ exc) ⊆ R from Finset.inter_subset_left)
 have more:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum plus) (Finset.sum_le_sum highloss))
    (Finset.sum_le_sum awayloss)).trans total
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter,
   Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul] at more
 have eq:((s ∪ exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 rw[eq,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint sep] at more
 have inter2:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
 have inter3:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right)
 have high:3*R.card≤4550+S.U.natDegree:=by
  by_cases hi:S.U.natDegree≤8192
  · have low:=Narrow62.price62 η f joint hi
    omega
  exact price f joint (lt_of_not_ge hi)
 omega
def JetWindow63 (B J D:F[X]) (R:Finset F) (m ex v off h:ℕ):Prop:=
 2090+h<2*m+2*ex+16*v+4*off ∧ 2*m+2*ex+16*v+4*off≤4550+h ∧
 R.card≤m ∧ ∃ (η:BF64 →+* F) (S:Source F) (p g:F[X]),
  Split60 S η p ∧ g≠0 ∧ J=g*S.J^(2^8) ∧ D=g*S.e^(2^8) ∧
  S.U.natDegree+g.natDegree=B.natDegree ∧ g.derivative=0 ∧ Joint S R ∧
  4*m+2*ex+16*v+4*off≤g.natDegree+4*R.card ∧
  2090+S.U.natDegree+m<4*R.card ∧ 3*R.card≤4550+S.U.natDegree ∧
  R.card≤S.U.natDegree ∧ R.card≤S.J.natDegree ∧
  1024≤S.U.natDegree ∧ S.U.natDegree≤22784 ∧
  (0<S.e.natDegree → 2048≤S.U.natDegree)
set_option maxHeartbeats 3200000 in
theorem finish_jet63 [IsAlgClosed F] (price:JointPrice62 F) (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
  (h:ℕ) (s R:Finset F)
  (triples exc:Finset F) (sep:Disjoint s exc) (dis:Disjoint (s ∪ exc) triples)
  (outside:Finset F) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4: ∀ x∈outside,4≤B.rootMultiplicity x)
  (bn:B≠0) (derB:D=B.derivative) (hit3: ∀ x∈triples,16≤ B.rootMultiplicity x)
  (bd:B.natDegree≤ s.card+h)
  (small:s.card+h ≤317000)
  (der:D.derivative=0)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0)
  (sub:R ⊆ s)
  (hit: ∀ x∈R,M.eval x=0∧B.eval x=0∧D.eval x≠0)
  (dirty: ∀ x∈s,x∉R→4≤B.rootMultiplicity x)
  (first: ∀ x∈s ∪ exc,x∉R→B.eval x=0∧D.eval x=0):
  R.card=0 ∨
   2*s.card+2*exc.card+16*triples.card+4*outside.card≤2090+h ∨
   JetWindow63 B J D R s.card exc.card triples.card outside.card h:=by
 by_cases empty:R.card=0
 ·omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
 have dn:D≠0:=by intro n;apply (hit _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=make_jet60 η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
 have joint:Joint S R:=by
  intro y hy
  obtain ⟨m,b,d⟩:=hit y hy
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at der
  exact (mul_eq_zero.mp der).resolve_right ep
 have lost (y:F) (hy:y∈(s ∪ exc) \ R):0< g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy
  obtain ⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have lost2 (y:F) (hy:y∈(s ∪ exc) \ R):2≤ g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (lost y hy)
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have deep (y:F) (k:ℕ) (hy:k+1≤B.rootMultiplicity y):k≤g.rootMultiplicity y:=by
  have lowD:k≤D.rootMultiplicity y:=by
   rw[derB]
   have d':=der_order48 B y (by rwa [← derB])
   omega
  have lowJ:k≤J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp lowD) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [← hd]),ed] at lowD
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [← hj]),ed] at lowJ
   omega
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have even60 (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (derivative_odd60 g y gn (by omega)).1 gd
 have highloss (y:F) (hy:y∈triples):16≤g.rootMultiplicity y:=by
  have r:=deep y 15 (hit3 y hy)
  have:=even60 y
  omega
 have awayloss (y:F) (hy:y∈outside):4≤g.rootMultiplicity y:=by
  have r:=deep y 3 (hit4 y hy)
  have:=even60 y
  omega
 have plus (y:F) (hy:y∈(s ∪ exc) \ R):
   2+(if y∈s then 2 else 0)≤g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=deep y 3 (dirty y hh (Finset.mem_sdiff.mp hy).2)
   have:=even60 y
   omega
  next=>exact lost2 y hy
 have dis3:Disjoint ((s ∪ exc) \ R) triples:=
  Finset.disjoint_left.mpr fun _ hy ht=> Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
 have dis4:Disjoint (((s ∪ exc) \ R) ∪ triples) outside:=
  Disjoint.mono_left (Finset.union_subset_union (Finset.sdiff_subset) (Finset.Subset.refl _)) away
 have total:=sum_multiplicities_le_degree g ((((s ∪ exc) \ R) ∪ triples) ∪ outside)
 rw[Finset.sum_union dis4,Finset.sum_union dis3] at total
 have inter:=Finset.card_le_card (show R ∩ (s ∪ exc) ⊆ R from Finset.inter_subset_left)
 have more:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum plus) (Finset.sum_le_sum highloss))
    (Finset.sum_le_sum awayloss)).trans total
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter,
   Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul] at more
 have eq:((s ∪ exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 rw[eq,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint sep] at more
 have inter2:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
 have inter3:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right)
 have high:3*R.card≤4550+S.U.natDegree:=by
  by_cases hi:S.U.natDegree≤8192
  · have low:=Narrow62.price62 η f joint hi
    omega
  exact price f joint (lt_of_not_ge hi)
 right
 by_cases paid:2*s.card+2*exc.card+16*triples.card+4*outside.card≤2090+h
 ·exact Or.inl paid
 right
 have subC:=Finset.card_le_card sub
 have old:2*s.card+2*exc.card+16*triples.card+4*outside.card≤4550+h:=by omega
 have cost:4*s.card+2*exc.card+16*triples.card+4*outside.card≤g.natDegree+4*R.card:=by
  omega
 have miss:2090+S.U.natDegree+s.card<4*R.card:=by omega
 have u:R.card≤S.U.natDegree:=by
  by_contra! gt
  exact f.un (vanish_on S.U R gt (fun y hy=>(joint y hy).2.1))
 have j:R.card≤S.J.natDegree:=by
  by_contra! gt
  exact f.jn (vanish_on S.J R gt (fun y hy=>(joint y hy).1))
 have top:=f.top
 have jd:=f.jd
 have lb:1024≤S.U.natDegree:=by clear * - miss subC u top;omega
 have ub:S.U.natDegree≤22784:=by clear * - miss subC top jd j;omega
 have ep:0<S.e.natDegree → 2048≤S.U.natDegree:=by
  intro pos
  by_contra! sm
  have b:=cut_card (Pole53.at6_9344 η f pos (by omega)) joint
  clear * - miss subC sm top b
  omega
 exact ⟨lt_of_not_ge paid,old,subC,η,S,p,g,f,gn,hj,hd,dy,gd,joint,
        cost,miss,high,u,j,lb,ub,ep⟩
end
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open B6443Zero B6430Wall1Hasse2 B6430ZeroMiddleDirect
open Polynomial B6444Field B6444Jet
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
section
theorem both60 (x:F) (J D:F[X]) (k:ℕ) (hn:hasseD k J D≠0):
  J.rootMultiplicity x+D.rootMultiplicity x≤(hasseD k J D).rootMultiplicity x+k:=by
 apply Nat.sub_le_iff_le_add.mp
 apply (le_rootMultiplicity_iff hn).mpr
 have loss (P:F[X]):(X-C x)^(P.rootMultiplicity x-k)∣hasseDeriv k P:=by
  obtain ⟨U,h⟩:=pow_rootMultiplicity_dvd P x
  have t:=order43_loss x U (P.rootMultiplicity x) k
  rwa [←h] at t
 apply dvd_add
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd D x) (loss J)
  rw[←pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd J x) (loss D)
  rw[←pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
theorem low_price60 (a j h d r n m v u w p:ℕ)
  (nn:n≤1) (mm:m≤1) (vv:v≤1) (tr:v=1→16≤h)
  (grad:2*a+10*u+j=5*w+12*n+8*m) (even:j%2=0)
  (clean:m=1→h=0→0<a) (other:m=0→h=0→z43other a j)
  (slim:n=0→m=0→h=1→0<j→a=0)
  (der:h+m≤d+1)
  (unit:m=0→h≤1→0<j→d=0)
  (hi:p≤4∨p=8∨p=16) (div:d=0→(p=8→8∣j)∧(p=16→16∣j)) (loss:j+d≤r+p):
  2*j+156*v≤5*a+16*n+27*m+10*h+4*r:=by
 have ph:p≤16:=by clear * - hi;omega
 have gap:j≤16+r:=by clear * - ph loss;omega
 by_cases big:4≤h
 ·clear * - der ph loss vv tr big;omega
 have vz:v=0:=by clear * - vv tr big;omega
 by_cases neg:j=0
 ·clear * - vz neg;omega
 have pos:0<j:=by clear * - neg;omega
 by_cases met:m=1
 ·have paid:=clean met
  clear * - gap met paid vz;omega
 have m0:m=0:=by clear * - met mm;omega
 by_cases h00:h=0
 ·have ds:=unit m0 (by rw[h00];decide) pos
  obtain ⟨d8,d16⟩:=div ds
  rcases other m0 h00 with ne|⟨dv,q,eq⟩
  ·clear * - vz ne grad m0 loss hi d8 d16 even
   rcases hi with hi|hi|hi
   ·omega
   ·have h8:=d8 hi
    by_cases eq:j=8
    ·by_cases an:a=3
     ·by_cases nn:n=0<;>omega
     omega
    omega
   ·have h16:=d16 hi
    by_cases eq:j=16
    ·by_cases an:a=6
     ·by_cases nn:n=0<;>omega
     omega
    omega
  by_cases z:q=0
  ·clear * - vz eq z dv grad m0 loss hi d8 d16
   rcases hi with hi|hi|hi
   ·omega
   ·have h8:=d8 hi
    omega
   ·have h16:=d16 hi
    omega
  by_cases pp:p=16
  ·have hp:=d16 pp
   have high:16<j:=by clear * - eq z;omega
   clear * - hp loss pp vz high;omega
  clear * - eq z hi loss pp vz;omega
 by_cases hh:h=1
 ·have ds:=unit m0 hh.le pos
  obtain ⟨d8,d16⟩:=div ds
  have nz:n=0→a=0:=fun h0=>slim h0 m0 hh pos
  clear * - loss hh grad hi vz nz d8 d16 m0
  rcases hi with h4|h8|h16
  ·omega
  ·have hp:=d8 h8
   clear d8 d16
   omega
  have hp:=d16 h16
  clear d8 d16
  by_cases b:j=16
  ·rw[b] at grad ⊢
   by_cases p:n=0
   ·have a0:=nz p
    clear * - p a0 grad m0;omega
   clear * - p grad m0 vz hh
   by_cases nn:n=1<;>by_cases b:a=0<;>by_cases t:a=1<;>omega
  clear * - hp loss h16 b vz;omega
 clear * - h00 hh big loss der ph grad even vz m0 pos
 omega
end
section
private theorem unit_of_ord60 (P:F[X]) (x:F) (pn:P≠0) (zero:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos pn).mpr t) zero
theorem small_hasse60 [IsAlgClosed F] (a M J B H W:F[X]) (μ:F) (s₀ s tr:Finset F)
  (hn:H≠0) (bn:B≠0) (jn:J≠0) (dn:B.derivative≠0) (mn:μ≠0)
  (eq:J=M*B.derivative+C μ*B) (jd:J.derivative=0) (bo:B=H*z43_poly s)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+J.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (hit:∀ x∈tr,16≤ H.rootMultiplicity x)
  (clean:∀ x∈s,H.rootMultiplicity x=0→0<a.rootMultiplicity x)
  (other:∀ x∉s,H.rootMultiplicity x=0→z43other (a.rootMultiplicity x) (J.rootMultiplicity x))
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<J.rootMultiplicity x→a.rootMultiplicity x=0)
  (k:ℕ) (low:k<5) (nz:hasseD (2^k) J B.derivative≠0)
  (van:∀ i,i<k→hasseD (2^i) J B.derivative=0):
  2*J.natDegree+156*tr.card≤5*a.natDegree+16*s₀.card+27*s.card+10*H.natDegree+
    4*(hasseD (2^k) J B.derivative).natDegree:=by
 let roots:=J.roots.toFinset ∪ tr
 let num (S:Finset F) (x:F):ℕ:=if x∈S then 1 else 0
 have numle (S:Finset F) (x:F):num S x≤1:=by unfold num;split<;>decide
 have pt (x:F) (_:x∈roots):2*J.rootMultiplicity x+156*num tr x≤
    5*a.rootMultiplicity x+16*num s₀ x+27*num s x+10*H.rootMultiplicity x+
    4*(hasseD (2^k) J B.derivative).rootMultiplicity x:=by
  have bv:B.rootMultiplicity x=H.rootMultiplicity x+num s x:=by
   rw[bo,rootMultiplicity_mul (mul_ne_zero hn (z43_poly_n _)),z43_poly_ord]
  have d:=der_order48 B x dn
  have o:2^k≤4∨2^k=8∨2^k=16:=by interval_cases k<;>decide
  refine low_price60 _ _ _ (B.derivative.rootMultiplicity x) _ (num s₀ x) (num s x) (num tr x)
    (M.rootMultiplicity x) (W.rootMultiplicity x) (2^k) (numle _ x) (numle _ x) (numle _ x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o ?_ (both60 x _ _ _ nz)
  ·intro hx;exact hit x (by simpa [num] using hx)
  ·have e:=grad x
   unfold num
   split_ifs at *<;>exact e
  ·by_contra odd
   exact (derivative_odd60 J x jn (by omega)).1 jd
  ·intro hx;exact clean x (by simpa [num] using hx)
  ·intro hx;exact other x (by simpa [num] using hx)
  ·intro h₀ h₁
   exact slim x (by simpa [num] using h₀) (by simpa [num] using h₁)
  ·omega
  ·intro hm h0 hp
   by_contra hh
   have dz:B.derivative.eval x=0:=(rootMultiplicity_pos dn).mp (Nat.pos_of_ne_zero hh)
   have z:J.eval x=0:=(rootMultiplicity_pos jn).mp hp
   rw[eq,eval_add,eval_mul,eval_mul,dz,mul_zero,zero_add,eval_C] at z
   have be:B.IsRoot x:=(mul_eq_zero.mp z).resolve_left mn
   have pr:=(rootMultiplicity_pos bn).mpr be
   exact z43_unit1 B x bn (by omega) dz
  ·intro dz
   have v:=order43_div x J B.derivative jn (unit_of_ord60 _ x dn dz) k van
   exact ⟨fun e=>e ▸ v,fun e=>e ▸ v⟩
 have h:=Finset.sum_le_sum pt
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 have count (S:Finset F):(∑ x∈roots,num S x)=(roots ∩ S).card:=by
  unfold num
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,smul_eq_mul,mul_one]
 rw[count,count,count,Finset.inter_eq_right.mpr (show tr⊆roots from Finset.subset_union_right),
  sum_multiplicities_eq_degree J roots Finset.subset_union_left] at h
 have a1:=sum_multiplicities_le_degree a roots
 have a2:=sum_multiplicities_le_degree H roots
 have a3:=sum_multiplicities_le_degree (hasseD (2^k) J B.derivative) roots
 have a4:=Finset.card_le_card (show roots ∩ s₀⊆s₀ from Finset.inter_subset_right)
 have a5:=Finset.card_le_card (show roots ∩ s⊆s from Finset.inter_subset_right)
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial B6445Zero
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
theorem short_clear60 (a c M W d v:F[X]) (μ:F) (mn:μ≠0) (wn:W≠0)
  (dn:d≠0) (grad:(a*c).derivative=W)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4)):
  ∃ U:F[X],M.derivative=C μ∧C μ*U^4=a^2*(C μ*(a*c)+W*M):=by
 have wd:W.derivative=0:=by rw[←grad];exact twice_der47 _
 have de:=congrArg derivative normal
 simp only[derivative_mul,derivative_C,derivative_add,char2_derivative_pow4,char2_derivative_sq,
  zero_mul,mul_zero,zero_add,add_zero,wd,grad] at de
 have md:M.derivative=C μ:=by
  apply mul_left_cancel₀ (mul_ne_zero wn (pow_ne_zero 4 dn))
  linear_combination -de
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[←map_mul,mul_inv_cancel₀ mn,map_one]
 have eq:C μ*(a*v)^4=d^4*(a^2*(C μ*(a*c)+W*M)):=by
  linear_combination -(a^2)*normal- (a^2*W*M*d^4)*CharTwo.two_eq_zero (R:=F[X])
 have dv:d∣a*v:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*(a^2*(C μ*(a*c)+W*M)),?_⟩
  linear_combination C (μ⁻¹)*eq-((a*v)^4)*un
 obtain ⟨U,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨U,md,mul_left_cancel₀ (pow_ne_zero 4 dn) ?_⟩
 linear_combination eq
private theorem fourth60 (x y:F[X]):(x+y)^4=x^4+y^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul,← pow_mul]
theorem short_root60 (a c M W P V n m H U:F[X]) (μ:F) (mn:μ≠0)
  (m0:M≠0) (md:M.derivative=C μ)
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
  ∃ A:F[X],M^3*A=n^4*m^2*(a*V+W*U) ∧
   C μ*A^4=(a*n)^4*(H*m).derivative:=by
 let B:=H*m
 let R:=n^4*m^2*(a*V+W*U)
 have jj:=z43_gradient a c M W P V n m H fr grad factor
 change a^2*M^10*(M*B).derivative=_ at jj
 rw[derivative_mul,md] at jj
 rw[fr] at factor
 have eq:C μ*R^4=(M^3)^4*((a*n)^4*B.derivative):=by
  dsimp only[R]
  rw[mul_pow,mul_pow,fourth60,mul_pow,mul_pow]
  dsimp only[B] at jj ⊢
  linear_combination W^4*n^16*m^8*form-a^2*M*n^4*jj+C μ*a^3*n^4*m*factor +
   (C μ*n^4*m*a^4*M^11*H)*CharTwo.two_eq_zero (R:=F[X])
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[←map_mul,mul_inv_cancel₀ mn,map_one]
 have dv:M^3∣R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*((a*n)^4*B.derivative),?_⟩
  linear_combination C (μ⁻¹)*eq-R^4*un
 obtain ⟨A,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨A,h.symm,mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 3 m0)) ?_⟩
 change (M^3)^4*(C μ*A^4)=(M^3)^4*((a*n)^4*B.derivative)
 linear_combination eq
theorem short_derive60 (a c M W V n m U A u l:F[X])
  (rel: M^3*A=n^4*m^2*(a*V+W*U)) (grad:(a*c).derivative=W)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0):
  M^2*(M*A).derivative=n^4*m^2*W*(u+U.derivative):=by
 have wd:W.derivative=0:=by rw[←grad];exact twice_der47 _
 have eq:M^2*(M*A)=n^4*m^2*(a^2*l+a*c*u+W*U):=by
  rw[vp] at rel
  linear_combination rel
 have de:=congrArg derivative eq
 rw[derivative_mul,char2_derivative_sq,zero_mul,zero_add] at de
 conv_rhs at de =>
  rw[derivative_mul,derivative_mul,char2_derivative_sq,char2_derivative_pow4,zero_mul,mul_zero,
   zero_add,zero_mul,zero_add,derivative_add,derivative_add,derivative_mul,derivative_mul,grad,
   derivative_mul,wd,ud,ld,char2_derivative_sq]
 linear_combination de
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open Polynomial B6445Zero B6430ZeroMiddleDirect
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem short_identity60 (M B A J:F[X]) (μ:F)
  (md:M.derivative=C μ) (je:J=(M*B).derivative):
  C μ*(A*B).derivative=A.derivative*J+(M*A).derivative*B.derivative:=by
 rw[je,derivative_mul,derivative_mul,derivative_mul,md]
 linear_combination -(A.derivative*M*B.derivative)*CharTwo.two_eq_zero (R:=F[X])
private theorem short_order60 (M B A a n m J W r:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:m.rootMultiplicity x≤1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (grad:a^2*M^10*J=W^5*n^12*m^8)
  (cost:ℕ) (good:cost=0∨(cost=32∧16≤B.rootMultiplicity x))
  (en:(A*B).derivative≠0):
  2*a.rootMultiplicity x+J.rootMultiplicity x+cost≤5*(A*B).derivative.rootMultiplicity x:=by
 have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
 have cn:C μ≠0:=C_ne_zero.mpr mn
 have bn:B.derivative≠0:=by
  intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
  rw[Ae,e,mul_zero]
 have val:=congrArg (fun p:F[X]=>p.rootMultiplicity x) grad
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
   rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ M0,rootMultiplicity_pow_eq _ wn,
   rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm] at val
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) Ae
 rw[rootMultiplicity_mul (mul_ne_zero cn (pow_ne_zero 4 An)),rootMultiplicity_C_ne_zero _ mn,
  rootMultiplicity_pow_eq _ An,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bn),
  rootMultiplicity_pow_eq _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have pay:cost=0∨(cost=32∧15≤J.rootMultiplicity x∧15≤B.derivative.rootMultiplicity x):=by
  rcases good with hz|⟨c,hb⟩
  ·exact .inl hz
  have b0:B≠0:=by intro e;rw[e,rootMultiplicity_zero] at hb;omega
  have q:=der_order48 (M*B) x (by rwa [←je])
  rw[←je,rootMultiplicity_mul (mul_ne_zero M0 b0)] at q
  have w:=der_order48 B x bn
  exact .inr ⟨c,by omega,by omega⟩
 let k:=(2*a.rootMultiplicity x+J.rootMultiplicity x+cost+4)/5
 have l:(X-C x)^k∣A.derivative*J:=by
  by_cases dz:A.derivative=0
  ·rw[dz,zero_mul];exact dvd_zero _
  rw[←le_rootMultiplicity_iff (mul_ne_zero dz jn),rootMultiplicity_mul (mul_ne_zero dz jn)]
  have dr:=der_order48 A x dz
  dsimp only[k]
  rcases pay with zero | pay
  case inr => omega
  by_cases ay:a.rootMultiplicity x=1
  ·by_cases nz:n.rootMultiplicity x=0
   ·have jp:0<J.rootMultiplicity x:=by omega
    omega
   omega
  omega
 have z:(X-C x)^k∣(M*A).derivative*B.derivative:=by
  by_cases dz:(M*A).derivative=0
  ·rw[dz,zero_mul];exact dvd_zero _
  have nz:n^4*m^2*W*r≠0:=by rw[←der];exact mul_ne_zero (pow_ne_zero 2 M0) dz
  have dd:=congrArg (fun p:F[X]=>p.rootMultiplicity x) der
  rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) dz),rootMultiplicity_pow_eq _ M0,
   rootMultiplicity_mul nz,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn)
     (pow_ne_zero 2 mm)) wn),rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
   rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm] at dd
  rw[←le_rootMultiplicity_iff (mul_ne_zero dz bn),rootMultiplicity_mul (mul_ne_zero dz bn)]
  dsimp only[k]
  omega
 have h:=dvd_add l z
 rw[←short_identity60 M B A J μ md je,←le_rootMultiplicity_iff (mul_ne_zero cn en),
  rootMultiplicity_mul (mul_ne_zero cn en),rootMultiplicity_C_ne_zero _ mn] at h
 dsimp only[k] at h
 omega
theorem short_zero60 [IsAlgClosed F] (M B A a n m J W r:F[X]) (μ:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:∀ x,m.rootMultiplicity x≤1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (grad:a^2*M^10*J=W^5*n^12*m^8)
  (tr:Finset F) (hit:∀ y∈tr,16≤B.rootMultiplicity y)
  (sz:B.natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*B.natDegree<4*M.natDegree+128*tr.card):
  M^2*A*J=B*(n^4*m^2*W*r):=by
 have flat:(A*B).derivative=0:=by
  by_contra en
  let s:=a.roots.toFinset ∪ J.roots.toFinset ∪ tr
  have hv (x:F) (_:x∈s):=short_order60 M B A a n m J W r μ x mn md je jn wn M0 an nn mm (simple x) Ae der grad
    (if x∈tr then 32 else 0) (by
     split
     ·exact .inr ⟨rfl,hit x (by assumption)⟩
     ·exact .inl rfl) en
  have cost:=Finset.sum_le_sum hv
  have sum:(∑ x∈s,if x∈tr then (32:ℕ) else 0)=tr.card*32:=by
   rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul]
   have f:s.filter (fun x=>x∈tr)=tr:=by ext;simp[s];tauto
   rw[f]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum,
   sum_multiplicities_eq_degree a s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)),
   sum_multiplicities_eq_degree J s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h))] at cost
  have top:=sum_multiplicities_le_degree (A*B).derivative s
  have cn:C μ≠0:=C_ne_zero.mpr mn
  have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
  have bn:B.derivative≠0:=by
   intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
   rw[Ae,e,mul_zero]
  have dc:=congrArg natDegree Ae
  rw[natDegree_C_mul mn,natDegree_pow,natDegree_mul (pow_ne_zero 4 (mul_ne_zero an nn)) bn,
   natDegree_pow,natDegree_mul an nn] at dc
  have db:=natDegree_derivative_le B
  have ep:=(natDegree_derivative_le (A*B)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have jd:J.natDegree=M.natDegree+B.derivative.natDegree:=by
   rw[je,derivative_mul,md,add_comm,natDegree_add_eq_left_of_natDegree_lt,natDegree_mul M0 bn]
   rw[natDegree_C_mul mn,natDegree_mul M0 bn]
   omega
  omega
 rw[←der,je]
 have e:(A*B).derivative=0:=flat
 rw[derivative_mul] at e
 rw[derivative_mul,derivative_mul]
 linear_combination M^3*e-(M^3*B*A.derivative)*CharTwo.two_eq_zero (R:=F[X])
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open Polynomial B6445Zero B6430ZeroMiddleDirect
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem low60 (p:F[X]) (x:F) (ne:p≠0) (m:ℕ) (lt:m≤p.rootMultiplicity x):
  (X-C x)^m∣p:=(le_rootMultiplicity_iff ne).mp lt
private theorem simple_u60 (a c W P V u l:F[X]) (x:F)
  (κ:ℕ) (k:1≤κ) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (fr:P=a*V^4+c*W^4) (vp:V=a*l+c*u)
  (cd:κ≤c.rootMultiplicity x) (ld:(X-C x)^κ∣l)
  (ap:2≤a.rootMultiplicity x) (wd:a.rootMultiplicity x+κ-1≤W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):u.eval x≠0:=by
 intro uz
 have up:X-C x∣u:=dvd_iff_isRoot.mpr uz
 have vd:(X-C x)^(κ+1)∣V:=by
  rw[vp]
  apply dvd_add
  ·rw[add_comm,pow_add];exact mul_dvd_mul (low60 a x an 1 (by omega)) ld
  ·rw[pow_succ];exact mul_dvd_mul (low60 c x cn _ cd) up
 let j:=a.rootMultiplicity x+4*κ+1
 have high:(X-C x)^j∣P:=by
  rw[fr]
  apply dvd_add
  ·have v:=(mul_dvd_mul (low60 a x an _ le_rfl) (pow_dvd_pow_of_dvd vd 4))
   rw[←pow_mul,←pow_add] at v
   exact (pow_dvd_pow _ (by unfold j;omega)).trans v
  ·have r:=mul_dvd_mul (low60 c x cn _ cd) (pow_dvd_pow_of_dvd (low60 W x wn _ le_rfl) 4)
   rw[←pow_mul,←pow_add] at r
   exact (pow_dvd_pow _ (by unfold j;omega)).trans r
 rw[←le_rootMultiplicity_iff pn] at high
 dsimp only[j] at high
 omega
private theorem simple_U60 (a c W M U:F[X]) (x:F) (μ:F)
  (mn:μ≠0) (cn:c≠0) (wn:W≠0) (M0:M≠0) (an:a≠0)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M))
  (mp:M.rootMultiplicity x=1) (ap:2≤a.rootMultiplicity x)
  (cp:1≤c.rootMultiplicity x) (wp:2≤W.rootMultiplicity x):U.derivative.eval x=0:=by
 by_cases uz:U=0
 ·rw[uz,derivative_zero,eval_zero]
 have dv:(X-C x)^5∣C μ*U^4:=by
  rw[form,show 5=2*2+1 by decide,pow_add,pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (low60 a x an _ ap) 2) (dvd_add ?_ ?_)
  ·exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (low60 c x cn _ cp) _) _
  ·exact dvd_mul_of_dvd_right (low60 M x M0 1 mp.ge) _
 rw[←le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  rootMultiplicity_pow_eq _ uz,rootMultiplicity_C_ne_zero μ mn] at dv
 obtain ⟨b,hb⟩:=low60 U x uz 2 (by omega)
 rw[hb,derivative_mul,char2_derivative_sq,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,
  eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),zero_mul]
theorem simple60 [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+128*tr.card)
  (mp:M.rootMultiplicity x=1) (np:n.rootMultiplicity x=0)
  (bp:H.rootMultiplicity x+m.rootMultiplicity x=1)
  (κ:ℕ) (kt:κ+2*m.rootMultiplicity x=3)
  (cd:κ≤c.rootMultiplicity x) (lp:(X-C x)^κ∣l)
  (wd:a.rootMultiplicity x+κ-1≤W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):
  a.rootMultiplicity x≤1:=by
 by_contra! h
 have sm:=simple x
 obtain ⟨U,md,form⟩:=short_clear60 a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=short_root60 a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=short_derive60 a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bo:B.rootMultiplicity x=1:=by rw[show B=H*m from rfl,rootMultiplicity_mul b0,bp]
 have bx:B.derivative.eval x≠0:=z43_unit1 B x b0 bo
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=z43_gradient a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=short_zero60 M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have uv:=simple_u60 a c W P V u l x κ (by omega) an cn wn pn fr vp cd lp h wd pp
 have Uv:=simple_U60 a c W M U x μ mn cn wn M0 an form mp h (by omega) (by omega)
 have rv:(u+U.derivative).eval x≠0:=by rw[eval_add,Uv,add_zero];exact uv
 have rn:u+U.derivative≠0:=fun e=>rv (by rw[e,eval_zero])
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)) wn
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) an0),rootMultiplicity_pow_eq _ M0,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
  rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm,rootMultiplicity_eq_zero rv,mp,np,bo] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 an0)),
  rootMultiplicity_C_ne_zero _ mn,rootMultiplicity_pow_eq _ an0,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd),
  rootMultiplicity_pow_eq _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn),
  rootMultiplicity_eq_zero bx,np] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ M0,rootMultiplicity_pow_eq _ wn,
  rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm,np,mp] at jo
 omega
