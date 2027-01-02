import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70
import ProximityPrize.SubmissionBinaryLower.WallMass12869
set_option Elab.async false
set_option linter.all false
section ProofsTEdgePaid70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
lemma ldL{x:ℕ→ℚ}{h H y m:ℤ}{db d:ℕ}{c:ℚ}
 (b:aqr x h H y m db d c)(e:hDt H y m):up6 x db d c:=by
 rcases e with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a
 ·exact lde b a
 ·exact ldl b a
 ·exact ldm b a
 ·exact ldn b a
 ·exact ldo b a
 ·exact ldp b a
 ·exact ldq b a
 ·exact ldr b a
 ·exact lds b a
 ·exact ldt b a
 ·exact ldf b a
 ·exact ldg b a
 ·exact ldh b a
 ·exact ldi b a
 ·exact ldj b a
 ·exact ldk b a
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePaid70
section ProofsTEdgeBonus70
namespace ProximityPrize.SubmissionBinaryLower.T60
open jZ
open Polynomial ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 3500000
private lemma mnw{F:Type*} [Field F](x:F){J E P Q:F[X]}
  (f:J≠0)(a:P≠0)(g:Q≠0)(b:IsCoprime P Q)(l:ajD J E P Q=0)
  (t:J.rootMultiplicity x=0)
  (u:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=1)
  (p:(J*E).derivative≠0):1<=(J*E).derivative.rootMultiplicity x:=by
 have m:al2 J E P Q=0:=by
  by_contra e
  exact(uw1 J E P Q f a).mpr e l
 have j:Q.rootMultiplicity x=0:=by
  by_contra n
  have c:Polynomial.X-C x∣P:=by
   rw[<- pow_one (Polynomial.X-C x),<- le_rootMultiplicity_iff a];omega
  have j:Polynomial.X-C x∣Q:=by
   rw[<- pow_one (Polynomial.X-C x),<- le_rootMultiplicity_iff g];omega
  exact(irreducible_X_sub_C x).not_isUnit (b.isUnit_of_dvd' c j)
 have c:P.rootMultiplicity x=1:=by omega
 have o:J.eval x≠0:=fun h=>by
  have:1<=J.rootMultiplicity x:=(le_rootMultiplicity_iff f).mpr
   (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have s:Q.eval x≠0:=fun h=>by
  have:1<=Q.rootMultiplicity x:=(le_rootMultiplicity_iff g).mpr
   (by simpa only[pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain⟨P₀,hp,hd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P a x
 rw[c,pow_one] at hp
 have q:P₀.eval x≠0:=fun h=>hd (dvd_iff_isRoot.mpr h)
 have r:P.eval x=0:=by rw[hp];simp
 have k:P.derivative.eval x≠0:=by
  rw[hp,derivative_mul,derivative_X_sub_C]
  simpa using q
 have d:Ny 1 J E=(J*E).derivative:=by
  unfold Ny;rw[hasseDeriv_one,derivative_mul];ring
 have h:=congrArg (Polynomial.eval x) m
 simp only[al2,agH,derivative_mul,eval_add,eval_mul,eval_zero,r,mul_zero,zero_mul,
   add_zero,zero_add,d] at h
 apply(le_rootMultiplicity_iff p).mpr
 rw[pow_one]
 apply dvd_iff_isRoot.mpr
 change (J*E).derivative.eval x=0
 rw[derivative_mul,eval_add,eval_mul,eval_mul]
 exact(mul_eq_zero.mp h).resolve_right
  (mul_ne_zero (mul_ne_zero k s) (mul_ne_zero o k))
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK(f:K[X])(h:f≠0):ji f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
attribute [local irreducible] jF
private lemma luj(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(P:J≠0)(D:e≠0)(S:(J*e).derivative≠0)
  (M:A.tA B=J^(2^j))(y:B.den=e^(2^j))
  (g:Finset L):
  4*(∑ x∈g,((2^j:ℕ):ℤ)*((J.map jK*e.map jK).derivative.rootMultiplicity x:ℤ)) <=
   4*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ)^j
 let b:=Kr (C A.eta) B.num B.den
 let a:=(C A.gamma)^4*b
 have k:b≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have U:a.natDegree=b.natDegree:=by
  unfold a
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) k,natDegree_pow,natDegree_C]
  omega
 have f:(2:ℕ)^(j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have G:a=jF*e^(2^(j+2))+J^(2^(j+2)):=by
  have n:jF*B.den^4=a+(A.tA B)^4:=B.amW
  rw[M,y,<- pow_mul,<- pow_mul,<- f] at n
  linear_combination -n-(J^(2^(j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have t:=edX (j+2) jF low high J e a ⟨lo,hi⟩ D lin split G
 have m:B.den.natDegree=H*e.natDegree:=by rw[y,natDegree_pow]
 have h:4*(H*(J*e).derivative.natDegree)<=4*B.den.natDegree+b.natDegree:=by
  have z:4*H*(a.natDegree/(2^(j+2)))<=a.natDegree:=by
   have w:4*H=2^(j+2):=by rw[f,mul_comm]
   rw[w]
   exact Nat.mul_div_le _ _
  have d:=Nat.mul_le_mul_left (4*H) t
  rw[Nat.mul_add] at d
  have N:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have O:4*H*e.natDegree=4*B.den.natDegree:=by rw[m];ring
  rw[N,O] at d
  omega
 have v:Function.Injective jK:=(algebraMap K L).injective
 have l:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[<- Polynomial.map_mul,derivative_map]
 have o:=uj9 (J.map jK*e.map jK).derivative g
 have u:=o.trans (show (J.map jK*e.map jK).derivative.natDegree=(J*e).derivative.natDegree by
  rw[l,natDegree_map_eq_of_injective v]).le
 have r:=(Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left H u)).trans h
 rw[<- Finset.mul_sum]
 exact_mod_cast r
lemma lMc(data:A.OR B r)(wf:ucl.aeF A r)
  (j l:ℕ)(wg:4<=j)(lj:l+2=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (z:A.tA B=J^(2^j))(y:B.den=e^(2^j))(a:EL)
  (wc:rationalDerivative a≠0)
  (O:ajD (J.map jK) (e.map jK) (ratModel a).num (ratModel a).denom=0)
  (c:Finset L)(U:HQ (ext (ji B.den))⊆c):
  ∃ bonus:L->ℤ,
  (8*(∑ x∈c,bonus x)<=12*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ)) /\
  ∀ x:L,brY ((2:ℤ)^l) (ord x (ext (ji (A.tA B)))) (ord x (ext (ji B.den)))
    (ord x a) (ord x (a+1)) (ord x (rationalDerivative a/a))
    (uf0 j J x) (bonus x):=by
 obtain⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,wa,aij⟩:=wf
 let H:ℤ:=((2^j:ℕ):ℤ)
 let d:=J.map jK
 let f:=e.map jK
 let P:=(ratModel a).num
 let Q:=(ratModel a).denom
 let wi:=rationalDerivative a/a
 have T:Function.Injective jK:=(algebraMap K L).injective
 have t:d≠0:=(Polynomial.map_ne_zero_iff T).mpr Jn
 have G:f≠0:=(Polynomial.map_ne_zero_iff T).mpr en
 have i (w:E)(wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:a≠0:=fun hz=>wc (by
  rw[hz,<- map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have wp:a+1≠0:=fun hz=>wc (by
  have h1:a=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,eKU⟩:=utr a rn
 obtain⟨hWn,hord_log⟩:=hlog_rel wc
 let gV:=ext (ji (A.tA B))
 let rV:=ext R
 let kV:=ext A.adO
 let dV:=ext (A.aeo B)
 let yV:=ext (A.Rq B)
 let zV:=ext (ji B.den)
 let bonus (x:L):ℤ:=H*(((d*f).derivative.rootMultiplicity x/2:ℕ):ℤ)+ord x zV
 have b:(0:ℤ)<H:=by dsimp only[H];positivity
 have wo:(d*f).derivative≠0:=by
  dsimp only[d,f]
  rw[<- Polynomial.map_mul,derivative_map];exact(Polynomial.map_ne_zero_iff T).mpr df
 have S:8*(∑ x∈c,bonus x)<=12*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold bonus
  rw[Finset.sum_add_distrib,Fh zV c U]
  have wm:jO zV=(B.den.natDegree:ℤ):=by
   unfold zV
   rw[uec _ _ (nzK _ B.abU),spatialDegree_algebraMap]
  rw[wm]
  have n:2*(∑ x∈c,H*(((d*f).derivative.rootMultiplicity x/2:ℕ):ℤ))=
    ∑ x∈c,H*((d*f).derivative.rootMultiplicity x:ℤ):=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun x _=> ?_
   have W:(d*f).derivative=agH d f:=by unfold agH;rw[derivative_mul]
   have wt:=diG x d f (W ▸ wo)
   rw[W]
   have wh:2*((agH d f).rootMultiplicity x/2)=(agH d f).rootMultiplicity x:=by omega
   have wd:(2:ℤ)*(((agH d f).rootMultiplicity x/2:ℕ):ℤ)=((agH d f).rootMultiplicity x:ℤ):=by
    exact_mod_cast wh
   linarith only[congrArg (H*·) wd]
  dsimp only[H,d,f] at n ⊢
  linarith only[n,luj A B j J e Jn en df z y c]
 refine⟨bonus,S,?_⟩
 intro x
 have hh:H=4*(2:ℤ)^l:=by dsimp only[H];rw[<-lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 obtain⟨kind,Sp⟩:=ujT D wa x
 obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width wa aij x Sp
 have k:=uk9 j J Jn x
 have q:=uk9 j e en x
 dsimp only at k q
 rw[<- z] at k
 rw[<- y] at q
 have M:H∣(data.Em x m).secondNumerator:=
  Int.dvd_iff_emod_eq_zero.mpr k.2.1
 have wr:H∣(data.Em x m).secondDenominator:=
  Int.dvd_iff_emod_eq_zero.mpr q.2.1
 have p:uf0 j J x=
   (data.Em x m).secondNumerator-H*((data.Em x m).secondNumerator/H % 2):=by
  change uf0 j J x=
   ord x (ext (ji (A.tA B)))-H*(ord x (ext (ji (A.tA B)))/H % 2)
  have N:((2^j:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=M
  dsimp only[H]
  rw[k.2.2.1,mul_sub,Int.mul_ediv_cancel' N]
 have g:(data.Em x m).secondNumerator=H*(d.rootMultiplicity x:ℤ):=by
  change ord x (ext (ji (A.tA B)))=_
  rw[z,map_pow,map_pow,tI x (i _ (nzK _ Jn)),LD]
 have s:(data.Em x m).secondDenominator=H*(f.rootMultiplicity x:ℤ):=by
  change ord x (ext (ji B.den))=_
  rw[y,map_pow,map_pow,tI x (i _ (nzK _ en)),LD]
 have h:(data.Em x m).secondNumerator=H ->
   d.rootMultiplicity x=1/\f.rootMultiplicity x=0:=by
  intro wb
  have v:d.rootMultiplicity x=1:=by
   rw[wb] at g;have:(d.rootMultiplicity x:ℤ)=1:=by nlinarith only[g,b]
   omega
  have wq:(data.Em x m).secondDenominator=0:=by
   rcases pr.coprime_second with h' | h'<;>omega
  have u:f.rootMultiplicity x=0:=by
   rw[wq] at s;have:(f.rootMultiplicity x:ℤ)=0:=by nlinarith only[s,b]
   omega
  exact⟨v,u⟩
 have we:(data.Em x m).secondNumerator=H->0<ord x a ->
   ord x a % 4≠2/\ord x a % 4≠3:=by
  intro wb o
  obtain⟨v,u⟩:=h wb
  rw[hord_root x] at o ⊢
  constructor
  ·intro h2;exact hNK x t G hPn hQn hcopPQ v u o (Or.inl h2) O
  ·intro h3;exact hNK x t G hPn hQn hcopPQ v u o (Or.inr h3) O
 have wl:(data.Em x m).secondDenominator<=bonus x:=by
  unfold bonus
  exact le_add_of_nonneg_left (mul_nonneg b.le (Int.natCast_nonneg _))
 have ep:0<=(data.Em x m).secondDenominator:=pr.second_denominator_nonneg
 have V:(data.Em x m).secondNumerator=0->ord x a=1->H<=bonus x:=by
  intro hg hb
  have hj:d.rootMultiplicity x=0:=by
   rw[hg] at g
   have:=(mul_eq_zero.mp g.symm).resolve_left b.ne'
   omega
  rw[hord_root x] at hb
  have nz:(d*f).derivative≠0:=by
   dsimp only[d,f]
   rw[<- Polynomial.map_mul,derivative_map];exact(Polynomial.map_ne_zero_iff T).mpr df
  have m1:1<=(d*f).derivative.rootMultiplicity x:=
   mnw x t hPn hQn hcopPQ O hj hb nz
  have wu:(d*f).derivative.rootMultiplicity x % 2=0:=
   diG x d f nz
  have m2:(1:ℤ)<=(((d*f).derivative.rootMultiplicity x/2:ℕ):ℤ):=by omega
  have ez:0<=ord x zV:=ep
  unfold bonus
  nlinarith only[m2,b,ez]
 have nc:=pr.second_numerator_nonneg
 have hc:0<=uf0 j J x:=(unj H _ _ (by
   have:=Nat.pow_le_pow_right (by decide:0<2) wg
   dsimp only[H]
   omega) nc M p).1
 change brY ((2:ℤ)^l) (data.Em x m).secondNumerator (data.Em x m).secondDenominator
   (ord x a) (ord x (a+1)) (ord x wi) (uf0 j J x) (bonus x)
 refine⟨hc,?_,?_,wl,?_,?_,?_⟩
 ·rw[<-hh,p]
  have wa:=mul_le_mul_of_nonneg_left (show (data.Em x m).secondNumerator/H%2<=1 by omega) b.le
  omega
 ·intro ws
  have eq:(data.Em x m).secondNumerator=2*H:=by rw[hh];omega
  rw[p,eq,Int.mul_ediv_cancel _ b.ne']
  norm_num
 ·rw[<-hh];exact V
 ·rw[<-hh];exact we
 ·rw[<-hh]
  intro hg hu hp
  obtain⟨v,u⟩:=h hg
  have hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by rw[<-hord_root x];exact hu
  have F:=hNM x t G hPn hQn hcopPQ hWn O v u hb
  have wj:=eKU wp x hu
  rw[wj] at hp ⊢
  unfold wi
  rw[hord_log x,hu,abs_zero,sub_zero]
  constructor
  ·exact F.1 (by exact_mod_cast hp)
  ·intro wk;exact F.2 (by exact_mod_cast wk)
