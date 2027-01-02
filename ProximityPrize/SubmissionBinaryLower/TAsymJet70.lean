import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section ProofsTAsymJet70
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F]{S:Source F}{P D:ℕ}{h l p:F[X]}
private def cVG(h u v:F[X])(k:Bool->ℕ)(i:Σ b:Bool,Bool×Fin (k b+1)):F[X]:=
 pick h 1 i.1*pick u v i.2.1*Polynomial.X^i.2.2.val
private lemma lXE{u v:F[X]}(k:Bool->ℕ)(f:h≠0)(n:u≠0)
  (m:IsCoprime u v)(d:v.natDegree<=u.natDegree)
  (c:∀ i,k i<u.natDegree)(du:u.natDegree+k false<h.natDegree)
  (w:(Σ b:Bool,Bool×Fin (k b+1))->F)(g:w≠0):
  (∑ i,C (w i)*cVG h u v k i)≠0:=by
 let r (i j:Bool):=row (fun t:Fin (k i+1)=>w ⟨i,j,t⟩)
 let q (i:Bool):=∑ j,pick u v j*r i j
 have a:(q false).natDegree<h.natDegree:=by
  apply lt_of_le_of_lt _ du
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add
   (by unfold pick;split;exact le_rfl;exact d) (arF _))
 have e:(∑ i,C (w i)*cVG h u v k i)=∑ i,pick h 1 i*q i:=by
  rw[Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold q
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold cVG
  ring
 rw[e]
 intro z
 have l:=pair_zero f (isCoprime_one_right) q a z
 apply g
 funext ⟨i,j,t⟩
 exact row_zero _ (pair_zero n m (r i) ((arF _).trans_lt (c i)) (l i) j) t
lemma Frame.f8r(f:Frame S P D h l p)(v:h.natDegree=D)(c n j M:ℕ)
  (A:max S.e.natDegree p.natDegree<=c)(V:n<S.U.natDegree)
  (du:S.U.natDegree+n<D)(bound:S.e.natDegree+n<=c+j)
  (le:j<=n)(N:3<=P)(high:D+S.U.natDegree+j<(M+1)*3)
  (r:(c+j+1)*3<2*(n+1)+2*(j+1)):Pb S M:=by
 have J:h≠0:=by intro z;rw[z,natDegree_zero] at v;omega
 let k:Bool->ℕ:=fun b=>if b then j else n
 let d:Bool->ℕ:=fun b=>if b then c else S.e.natDegree
 have B:GQ S 1 0 S.e.natDegree (1:F[X]):=by
  refine⟨OX S.e,aev S.e,?_⟩
  intro R _ _ σ x y nil s H I
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have G:GQ S 1 0 c h:=by
  refine⟨OX S.e*C h-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ A
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil s H I
  rw[f.ej,eval₂_add,eval₂_mul] at s
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination s
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have u:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let R:=cVG h S.U (S.e^S.ℓ) k
 have O (z):GQ S 1 S.ℓ (c+j) (R z):=by
  have a:GQ S 1 0 (d z.1) (pick h 1 z.1):=by
   cases z.1
   ·exact B
   ·exact G
  have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  have T:d z.1+k z.1<=c+j:=by cases z.1;exact bound;exact le_rfl
  have t:=z.2.2.isLt
  simpa [R,cVG] using ((a.mul b).shift z.2.2.val).raise
   (show d z.1+0+z.2.2.val<=c+j by omega)
 have top (z):(R z).natDegree<=D+S.U.natDegree+j:=by
  have b:(pick S.U (S.e^S.ℓ) z.2.1).natDegree<=S.U.natDegree:=by
   unfold pick;split;exact le_rfl;exact u
  have a:(pick h 1 z.1).natDegree+k z.1<=D+j:=by
   cases z.1<;>simp[pick,k,v]<;>omega
  apply natDegree_mul_le.trans
  have m:=natDegree_mul_le (p:=pick h 1 z.1) (q:=pick S.U (S.e^S.ℓ) z.2.1)
  rw[natDegree_X_pow]
  have t:=z.2.2.isLt
  omega
 have o:(c+j+1)*3<Fintype.card (Σ b:Bool,Bool×Fin (k b+1)):=by
  simp[Fintype.card_sigma,Fintype.sum_bool,k];omega
 have Q:∀i,k i<S.U.natDegree:=by intro i;unfold k;split<;>omega
 obtain⟨g,gn,dg,w⟩:=atq S R 1 S.ℓ (c+j) 3 _ O top
  (lXE k J f.un f.redU u Q (by change _+n<h.natDegree;omega)) (by rwa [f.len]) o
 exact⟨3,by decide,g,gn,dg.trans_lt high,w⟩
end
end ProximityPrize.SubmissionBinaryLower.DE
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma hV0(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(n:J≠0)(k:e≠0)
  (l:A.tA B=J^(2^3))(j:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  2097152<=34*(U.natDegree:ℤ)+4*(B.den.natDegree:ℤ)/\59920<=U.natDegree\/(96*Sw (A.tA B) U b<=2097152+35*(U.natDegree:ℤ)/\96*Sw (A.tA B) U b<=2097152+33*(U.natDegree:ℤ)+8*(B.den.natDegree:ℤ)):=by
 intro U
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 3 J e n k l j num b anF aFZ 65536
  (by decide) (Kt emb anF 4 (by decide) (by decide+kernel)) eC8
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 by_cases r:2097152<=34*S.U.natDegree+4*B.den.natDegree
 ·left;omega
 right
 have m:(linear emb aFZ).natDegree=65536:=Kt emb aFZ 16 (by decide) (by decide+kernel)
 let c:=S.U.natDegree/32
 let d:=2*c+S.e.natDegree
 let g:=c+2*S.e.natDegree
 let M:=(65536+S.U.natDegree+g)/3
 have o:=f.un
 have u:0<S.U.natDegree:=by omega
 have h:=f.f8r m c d g M
  (by unfold c;omega) (by unfold d c;omega) (by unfold d c;norm_num at dz;omega)
  (by unfold d g;omega) (by unfold d g c;omega) (by decide)
  (by unfold M;omega) (by unfold d g;omega)
 have v:=bound _ (f.witness h)
 unfold M g c at v
 omega
end ProximityPrize.SubmissionBinaryLower.DE
end
end ProofsTAsymJet70
section ProofsLevelU73
section UnitLevels67
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def Block(p:F[X]):Prop:=∃a:F[X],p=a^32
namespace Block
variable {u v:F[X]}
lemma deg(h:Block u):u.natDegree%32=0:=by
 obtain⟨a,rfl⟩:=h
 rw[natDegree_pow]
 omega
lemma add(h:Block u)(g:Block v):Block (u+v):=by
 obtain⟨a,rfl⟩:=h
 obtain⟨b,rfl⟩:=g
 exact⟨a+b,(add_pow_char_pow a b 2 5).symm⟩
lemma mul(h:Block u)(g:Block v):Block (u*v):=by
 obtain⟨a,rfl⟩:=h
 obtain⟨b,rfl⟩:=g
 exact⟨a*b,(mul_pow a b 32).symm⟩
lemma sc[PerfectRing F 2](h:Block u)(t:F):Block (C t*u):=by
 apply Block.mul _ h
 let z:=((frobeniusEquiv F 2).symm^[5]) t
 have a:z^32=t:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 t 5
 exact⟨C z,by rw[<-map_pow,a]⟩
end Block
structure Shape (l y:F[X]) where
 t:F[X]
 z:F[X]
 β:F
 γ:F
 δ:F
 q:F[X]
 dl:l.natDegree=16
 dy:y.natDegree=16
 dt:t.natDegree=8
 dz:z.natDegree=4
 dq:Block q
 qd:q.natDegree<=32
 low:l^2=t+C β*l+q
 high:y=C γ*l+C δ*t+z
lemma aJ9{p q:F[X]}(c:p.natDegree≠q.natDegree):
 (p+q).natDegree=max p.natDegree q.natDegree:=by
 rcases lt_or_gt_of_ne c with b|a
 ·rw[natDegree_add_eq_right_of_natDegree_lt b,max_eq_right b.le]
 rw[natDegree_add_eq_left_of_natDegree_lt a,max_eq_left a.le]
variable {l y:F[X]}(s:Shape l y)
lemma u4i{a b c:F[X]}(v:Block a)(w:Block b)(x:Block c):
 let n:=a*s.t+b*l+c
 (a≠0->a.natDegree+8<=n.natDegree)/\(b≠0->b.natDegree+16<=n.natDegree) /\
 c.natDegree<=n.natDegree /\
 (n.natDegree%32=0\/n.natDegree%32=8\/n.natDegree%32=16):=by
 have dt:=s.dt
 have dl:=s.dl
 have y:=v.deg
 have A:=w.deg
 have u:=x.deg
 have p:s.t≠0:=by intro m;rw[m,natDegree_zero] at dt;omega
 have o:l≠0:=by intro m;rw[m,natDegree_zero] at dl;omega
 have k:(a*s.t+b*l).natDegree=max (a*s.t).natDegree (b*l).natDegree:=by
  by_cases q:a=0
  ·simp[q]
  by_cases r:b=0
  ·simp[r]
  apply aJ9
  rw[natDegree_mul q p,natDegree_mul r o]
  omega
 have f:a=0/\(a*s.t).natDegree=0\/a≠0/\(a*s.t).natDegree=a.natDegree+8:=by
  by_cases z:a=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z p,dt]⟩
 have j:b=0/\(b*l).natDegree=0\/b≠0/\(b*l).natDegree=b.natDegree+16:=by
  by_cases z:b=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z o,dl]⟩
 dsimp only
 by_cases zero:a=0/\b=0
 ·simp[zero.1,zero.2,u]
 have d:(a*s.t+b*l+c).natDegree=max (a*s.t+b*l).natDegree c.natDegree:=by
  apply aJ9
  rcases f with e|e<;>obtain g|g:=j
  ·exact(zero ⟨e.1,g.1⟩).elim
  all_goals omega
 rw[d,k]
 rcases f with e|e<;>obtain g|g:=j
 all_goals
  refine⟨?_,?_,by omega,?_⟩
  ·intro h;first| exact(h e.1).elim | omega
  ·intro h;first| exact(h g.1).elim | omega
  ·omega
def uok(s:Shape l y)(r:F[X]):Prop:=
 ∃a b c:F[X],Block a/\Block b/\Block c/\r=a*s.t+b*l+c
lemma uok.plus{s:Shape l y}{r v:F[X]}
 (h:uok s r)(g:uok s v):uok s (r+v):=by
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=h
 obtain⟨d,e,f,hd,he,hf,rfl⟩:=g
 exact⟨a+d,b+e,c+f,ha.add hd,hb.add he,hc.add hf,by ring⟩
lemma uok.Tj{s:Shape l y}{r:F[X]}(h:uok s r):
 r.natDegree%32=0\/r.natDegree%32=8\/r.natDegree%32=16:=by
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=h
 exact(u4i s ha hb hc).2.2.2
variable [PerfectRing F 2]
lemma hEy{a:F[X]}(h:Block a):uok s (a*l^2):=by
 exact⟨a,C s.β*a,a*s.q,h,h.sc _,h.mul s.dq,by rw[s.low];ring⟩
lemma u5Y(a b c:F[X]):
 let w:=a^32*l^2+b^32*l+c^32
 uok s w/\32*a.natDegree<=w.natDegree /\
 32*b.natDegree<=w.natDegree/\32*c.natDegree<=w.natDegree+32 /\
 (w=0->a=0/\b=0/\c=0):=by
 intro w
 let B:=C s.β*a^32+b^32
 let G:=a^32*s.q+c^32
 have e:Block (a^32):=⟨a,rfl⟩
 have n:Block B:=(e.sc _).add ⟨b,rfl⟩
 have o:Block G:=(e.mul s.dq).add ⟨c,rfl⟩
 have d:w=a^32*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain⟨ab,bb,gb,_⟩:=u4i s e n o
 rw[<-d] at ab bb gb
 have k:(a^32).natDegree<=w.natDegree:=by
  by_cases z:a^32=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (ab z)
 have r:B.natDegree<=w.natDegree:=by
  by_cases z:B=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (bb z)
 have g:b^32=B-C s.β*a^32:=by unfold B;ring
 have j:c^32=G-a^32*s.q:=by unfold G;ring
 refine⟨⟨_,_,_,e,n,o,d⟩,by rwa[natDegree_pow] at k,?_,?_,?_⟩
 ·rw[<-natDegree_pow,g]
  exact(natDegree_sub_le _ _).trans (max_le r ((natDegree_C_mul_le _ _).trans k))
 ·rw[<-natDegree_pow,j]
  exact(natDegree_sub_le _ _).trans (max_le (gb.trans (Nat.le_add_right _ _))
   (natDegree_mul_le.trans (Nat.add_le_add k s.qd)))
 intro m
 have f:a^32=0:=by by_contra h;have:=ab h;rw[m,natDegree_zero] at this;omega
 have p:B=0:=by by_contra h;have:=bb h;rw[m,natDegree_zero] at this;omega
 rw[f,p,zero_mul,zero_mul,zero_add,zero_add] at d
 rw[p,f,mul_zero,sub_zero] at g
 rw[<-d,m,f,zero_mul,sub_zero] at j
 exact⟨eq_zero_of_pow_eq_zero f,eq_zero_of_pow_eq_zero g,eq_zero_of_pow_eq_zero j⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
end UnitLevels67
section UnitRoot67
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma u3M(p q:F[X]):
 hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private lemma uvf(p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
private lemma hCr(p:F[X]):hasseDeriv 2 (p^2)=(derivative p)^2:=by
 rw[pow_two,u3M,pow_two,mul_comm (hasseDeriv 2 p) p,add_right_comm,
  CharTwo.add_self_eq_zero,zero_add]
lemma u0E(a:F[X]):derivative (a^32)=0:=by
 rw[show (32:ℕ)=16*2 by decide,pow_mul,uvf]
private lemma k3M(a:F[X]):hasseDeriv 2 (a^32)=0:=by
 rw[show (32:ℕ)=(8*2)*2 by decide,pow_mul,hCr,pow_mul,uvf]
 simp
private lemma k39{x:F}{u:F[X]}(a:(Polynomial.X-C x)^3∣u):
 u.eval x=0/\(derivative u).eval x=0/\(hasseDeriv 2 u).eval x=0:=by
 obtain⟨p,rfl⟩:=a
 rw[pow_succ,u3M,u3M,derivative_mul,derivative_mul,uvf]
 simp[eval_add,eval_mul]
lemma b1T{a b c l:F[X]}{x:F}(f:(derivative l).eval x≠0)
 (g:(Polynomial.X-C x)^3∣a^32*l^2+b^32*l+c^32):
 a.eval x=0/\b.eval x=0/\c.eval x=0:=by
 obtain⟨u,v,w⟩:=k39 g
 simp only[map_add,derivative_mul,u0E,uvf,zero_mul,mul_zero,zero_add,
   add_zero,eval_mul,eval_pow] at v
 have d:b.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp v).resolve_right f)
 simp only[map_add,u3M,u0E,k3M,hCr,zero_mul,mul_zero,
   zero_add,add_zero,eval_add,eval_mul,eval_pow,d,zero_pow (by decide:(32:ℕ)≠0)] at w
 have e:a.eval x=0:=eq_zero_of_pow_eq_zero
   ((mul_eq_zero.mp w).resolve_right (pow_ne_zero _ f))
 simp only[eval_add,eval_mul,eval_pow,d,e,zero_pow (by decide:(32:ℕ)≠0),
    zero_mul,zero_add] at u
 exact⟨e,d,eq_zero_of_pow_eq_zero u⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
end UnitRoot67
section UnitThin67
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Fq Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
def akR:List BF64:=[iU 3219054769039023589,iU 4905658328622405976,iU 9790303672268925674,iU 12512217216284816199,iU 15564115458513917550]
def aph:List BF64:=[iU 1462363865569063631,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,1]
def aWo:List BF64:=[iU 13657924709529744658,iU 10691319207687222433,iU 12837109281354727646,iU 15046176037176858228]
def brc:List BF64:=[iU 2640793060517281414,iU 13245862441871548291,iU 15502004945857205487]
private lemma aNv:aFZ=plus akR (Fq.shift 5 aph):=by decide+kernel
private lemma eC9:Fq.sq anF=plus (plus aWo (Fq.scale (iU 9695297803910308202) anF)) (Fq.shift 5 [iU 955542819736927190]):=by decide+kernel
private lemma eDa:akR=plus (plus (Fq.scale (iU 1915357188908879222) anF) (Fq.scale (iU 8615348176850615613) aWo)) brc:=by decide+kernel
lemma bdT:linear η aFZ=linear η akR+(linear η aph)^32:=by
 unfold linear
 rw[aNv,afO,avk]
 rfl
lemma bHJ:(linear η aph).natDegree=2048:=
 Kt η aph 11 (by decide) (by decide+kernel)
def unt:Shape (linear η anF) (linear η akR) where
 t:=linear η aWo
 z:=linear η brc
 β:=η (iU 9695297803910308202)
 γ:=η (iU 1915357188908879222)
 δ:=η (iU 8615348176850615613)
 q:=(linear η [iU 955542819736927190])^32
 dl:=Kt η anF 4 (by decide) (by decide+kernel)
 dy:=Kt η akR 4 (by decide) (by decide+kernel)
 dt:=Kt η aWo 3 (by decide) (by decide+kernel)
 dz:=Kt η brc 2 (by decide) (by decide+kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 32 (ujC η _ 0 (by decide))
 low:=by
  unfold linear
  rw[<-lsq,eC9,afO,afO,amJ,avk]
  rfl
 high:=by
  unfold linear
  conv=>lhs;rw[eDa,afO,afO,amJ,amJ]
  rfl
lemma u0G(xs:List BF64):derivative (linear η xs)=C (η (Gg xs 0)):=by
 cases xs with
 | nil=>simp[linear,Fq.leval,Gg]
 | cons a as=>
  rw[cK8,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp[Gg]
lemma u1v:∃ a:F,a≠0/\derivative (linear η anF)=C a:=
 ⟨_,(map_ne_zero η).mpr (show Gg anF 0≠0 from by decide+kernel),u0G η _⟩
