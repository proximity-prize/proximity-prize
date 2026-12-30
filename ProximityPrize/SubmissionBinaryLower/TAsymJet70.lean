import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section ProofsTAsymJet70
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}
private def rect70 (h u v:F[X])(k:Bool -> ℕ)(i:Σ b:Bool,Bool × Fin (k b+1)):F[X] :=
 pick h 1 i.1 * pick u v i.2.1 * Polynomial.X^i.2.2.val
private lemma uCOE {u v:F[X]}(k:Bool -> ℕ)(f:h≠0)(un:u≠0)(uc:IsCoprime u v)(d:v.natDegree<=u.natDegree)(a:∀ i,k i<u.natDegree)(c:u.natDegree+k false<h.natDegree)(w:(Σ b:Bool,Bool × Fin (k b+1)) -> F)(g:w≠0) :
  (∑ i,C (w i)*rect70 h u v k i)≠0:=by
 let r (i j:Bool):=row (fun t:Fin (k i+1)=>w ⟨i,j,t⟩)
 let q (i:Bool):=∑ j,pick u v j*r i j
 have top:(q false).natDegree<h.natDegree:=by
  apply lt_of_le_of_lt _ c;apply natDegree_sum_le_of_forall_le;intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add
   (by unfold pick;split;exact le_rfl;exact d) (row_deg _))
 have e:(∑ i,C (w i)*rect70 h u v k i)=∑ i,pick h 1 i*q i:=by
  rw[Fintype.sum_sigma];apply Finset.sum_congr rfl;intro i _;unfold q;rw[Fintype.sum_prod_type,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;unfold r row;rw[Finset.mul_sum,Finset.mul_sum];apply Finset.sum_congr rfl;intro t _;unfold rect70;ring
 rw[e];intro z;have l:=pair_zero f (isCoprime_one_right) q top z;apply g;funext ⟨i,j,t⟩;exact row_zero _ (pair_zero un uc (r i) ((row_deg _).trans_lt (a i)) (l i) j) t
lemma Frame.asym70 (f:Frame S P D h l p)(r:h.natDegree=D)(c n j M:ℕ)(v:max S.e.natDegree p.natDegree<=c)(dk:n<S.U.natDegree)(du:S.U.natDegree+n<D)(bound:S.e.natDegree+n<=c+j)(le:j<=n)(ab:3<=P)(high:D+S.U.natDegree+j<(M+1)*3)(aa:(c+j+1)*3<2*(n+1)+2*(j+1)):Cut S M:=by
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at r;omega
 let k:Bool->ℕ:=fun b=>if b then j else n
 let d:Bool->ℕ:=fun b=>if b then c else S.e.natDegree
 have e0:Packed S 1 0 S.e.natDegree (1:F[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩;intro R _ _ σ x y nil hJ hU he;rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ v;apply max_le_max _ (here_deg p);exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he;rw[f.ej,eval₂_add,eval₂_mul] at hJ;simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval];change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_;rw[f.high R σ x y];linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _);have o:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let R:=rect70 h S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+j) (R z):=by
  have a:Packed S 1 0 (d z.1) (pick h 1 z.1):=by
   cases z.1
   .exact e0
   .exact e1
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  have bd:d z.1+k z.1<=c+j:=by cases z.1;exact bound;exact le_rfl
  have t:=z.2.2.isLt
  simpa [R,rect70] using ((a.mul b).shift z.2.2.val).raise
   (show d z.1+0+z.2.2.val<=c+j by omega)
 have top (z):(R z).natDegree<=D+S.U.natDegree+j:=by
  have b:(pick S.U (S.e^S.ℓ) z.2.1).natDegree<=S.U.natDegree:=by
   unfold pick;split;exact le_rfl;exact o
  have a:(pick h 1 z.1).natDegree+k z.1<=D+j:=by
   cases z.1 <;>simp [pick,k,r] <;>omega
  apply natDegree_mul_le.trans;have m:=natDegree_mul_le (p:=pick h 1 z.1) (q:=pick S.U (S.e^S.ℓ) z.2.1);rw[natDegree_X_pow];have t:=z.2.2.isLt;omega
 have s:(c+j+1)*3<Fintype.card (Σ b:Bool,Bool × Fin (k b+1)):=by
  simp [Fintype.card_sigma,Fintype.sum_bool,k];omega
 have sm:∀i,k i<S.U.natDegree:=by intro i;unfold k;split <;>omega
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R 1 S.ℓ (c+j) 3 _ pk top
  (uCOE k hn f.un f.redU o sm (by change _+n<h.natDegree;omega)) (by rwa [f.len]) s
 exact ⟨3,by decide,g,gn,dg.trans_lt high,w⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uCRQ (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(l:J≠0)(i:e≠0)(j:A.secondG B=J^(2^3))(h:B.den=e^(2^3))(num:2^3*J.natDegree=524288+B.den.natDegree)(g:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  2097152<=34*(U.natDegree:ℤ)+4*(B.den.natDegree:ℤ) /\ 59920<=U.natDegree \/ (96*Mass (A.secondG B) U g<=2097152+35*(U.natDegree:ℤ) /\ 96*Mass (A.secondG B) U g<=2097152+33*(U.natDegree:ℤ)+8*(B.den.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e l i j h num g low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U g<=(M:ℤ) at bound;have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top;change B.den.natDegree=8*S.e.natDegree at dz
 by_cases hi:2097152<=34*S.U.natDegree+4*B.den.natDegree
 .left;omega
 right
 have k:(linear emb high3).natDegree=65536:=udv emb high3 16 (by decide) (by decide +kernel)
 let c:=S.U.natDegree/32;let b:=2*c+S.e.natDegree;let d:=c+2*S.e.natDegree;let M:=(65536+S.U.natDegree+d)/3;have m:=f.un;have n:0<S.U.natDegree:=by omega
 have cut:=f.asym70 k c b d M
  (by unfold c;omega) (by unfold b c;omega) (by unfold b c;norm_num at dz;omega)
  (by unfold b d;omega) (by unfold b d c;omega) (by decide)
  (by unfold M;omega) (by unfold b d;omega)
 have v:=bound _ (f.witness cut);unfold M d c at v;omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
end ProofsTAsymJet70
section ProofsLevelU73
section UnitLevels67
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def Block (p:F[X]):Prop:=∃a:F[X],p=a^32
namespace Block
variable {u v:F[X]}
lemma deg (h:Block u):u.natDegree%32=0:=by
 obtain ⟨a,rfl⟩:=h;rw[natDegree_pow];omega
lemma add (h:Block u)(g:Block v):Block (u+v):=by
 obtain ⟨a,rfl⟩:=h;obtain ⟨b,rfl⟩:=g;exact ⟨a+b,(add_pow_char_pow a b 2 5).symm⟩
lemma mul (h:Block u)(g:Block v):Block (u*v):=by
 obtain ⟨a,rfl⟩:=h;obtain ⟨b,rfl⟩:=g;exact ⟨a*b,(mul_pow a b 32).symm⟩
lemma sc [PerfectRing F 2](h:Block u)(t:F):Block (C t*u):=by
 apply Block.mul _ h;let z:=((frobeniusEquiv F 2).symm^[5]) t;have a:z^32=t:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 t 5;exact ⟨C z,by rw[<-map_pow,a]⟩
end Block
structure Shape (l y:F[X]) where
 t:F[X]
 z:F[X]
 β:F
 γ:F
 δ:F
 q:F[X]
 dl : l.natDegree=16
 dy : y.natDegree=16
 dt : t.natDegree=8
 dz : z.natDegree=4
 dq:Block q
 qd : q.natDegree<=32
 low : l^2=t+C β*l+q
 high : y=C γ*l+C δ*t+z
lemma dom67 {p q:F[X]}(a:p.natDegree≠q.natDegree) :
 (p+q).natDegree=max p.natDegree q.natDegree:=by
 rcases lt_or_gt_of_ne a with lt|gt
 .rw[natDegree_add_eq_right_of_natDegree_lt lt,max_eq_right lt.le]
 rw[natDegree_add_eq_left_of_natDegree_lt gt,max_eq_left gt.le]
variable {l y:F[X]}(s:Shape l y)
lemma u4i {a b c:F[X]}(o:Block a)(p:Block b)(q:Block c) :
 let n:=a*s.t+b*l+c
 (a≠0→a.natDegree+8<=n.natDegree) /\ (b≠0→b.natDegree+16<=n.natDegree) /\
 c.natDegree<=n.natDegree /\
 (n.natDegree%32=0 \/ n.natDegree%32=8 \/ n.natDegree%32=16):=by
 have dt:=s.dt;have dl:=s.dl;have r:=o.deg;have db:=p.deg;have m:=q.deg;have i:s.t≠0:=by intro d;rw[d,natDegree_zero] at dt;omega
 have g:l≠0:=by intro d;rw[d,natDegree_zero] at dl;omega
 have k:(a*s.t+b*l).natDegree=max (a*s.t).natDegree (b*l).natDegree:=by
  by_cases za:a=0
  .simp[za]
  by_cases zb:b=0
  .simp[zb]
  apply dom67;rw[natDegree_mul za i,natDegree_mul zb g];omega
 have e:a=0 /\ (a*s.t).natDegree=0 \/ a≠0 /\ (a*s.t).natDegree=a.natDegree+8:=by
  by_cases z:a=0
  .exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z i,dt]⟩
 have f:b=0 /\ (b*l).natDegree=0 \/ b≠0 /\ (b*l).natDegree=b.natDegree+16:=by
  by_cases z:b=0
  .exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z g,dl]⟩
 dsimp only
 by_cases zero:a=0/\b=0
 .simp [zero.1,zero.2,m]
 have j:(a*s.t+b*l+c).natDegree=max (a*s.t+b*l).natDegree c.natDegree:=by
  apply dom67;rcases e with a0|a0 <;> obtain b0|b0:=f
  .exact (zero ⟨a0.1,b0.1⟩).elim
  all_goals omega
 rw[j,k];rcases e with a0|a0 <;> obtain b0|b0:=f
 all_goals
  refine ⟨?_,?_,by omega,?_⟩
  .intro h;first| exact (h a0.1).elim | omega
  .intro h;first| exact (h b0.1).elim | omega
  .omega
def uok (s:Shape l y)(r:F[X]):Prop:=
 ∃a b c:F[X],Block a /\ Block b /\ Block c /\ r=a*s.t+b*l+c
lemma uok.plus {s:Shape l y} {r v:F[X]}(h:uok s r)(g:uok s v):uok s (r+v):=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h;obtain ⟨d,e,f,hd,he,hf,rfl⟩:=g;exact ⟨a+d,b+e,c+f,ha.add hd,hb.add he,hc.add hf,by ring⟩
lemma uok.rest {s:Shape l y} {r:F[X]}(h:uok s r):
 r.natDegree%32=0 \/ r.natDegree%32=8 \/ r.natDegree%32=16:=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h;exact (u4i s ha hb hc).2.2.2
variable [PerfectRing F 2]
lemma uAp0 {a:F[X]}(h:Block a):uok s (a*l^2):=by exact ⟨a,C s.β*a,a*s.q,h,h.sc _,h.mul s.dq,by rw[s.low];ring⟩
lemma u5Y (a b c:F[X]):
 let w:=a^32*l^2+b^32*l+c^32
 uok s w /\ 32*a.natDegree<=w.natDegree /\
 32*b.natDegree<=w.natDegree /\ 32*c.natDegree<=w.natDegree+32 /\
 (w=0→a=0/\b=0/\c=0):=by
 intro w;let B:=C s.β*a^32+b^32;let G:=a^32*s.q+c^32;have e:Block (a^32):=⟨a,rfl⟩;have j:Block B:=(e.sc _).add ⟨b,rfl⟩;have k:Block G:=(e.mul s.dq).add ⟨c,rfl⟩;have d:w=a^32*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain ⟨ab,bb,gb,_⟩:=u4i s e j k;rw[<-d] at ab bb gb
 have i:(a^32).natDegree<=w.natDegree:=by
  by_cases z:a^32=0
  .simp[z]
  exact le_trans (Nat.le_add_right _ _) (ab z)
 have db:B.natDegree<=w.natDegree:=by
  by_cases z:B=0
  .simp[z]
  exact le_trans (Nat.le_add_right _ _) (bb z)
 have f:b^32=B-C s.β*a^32:=by unfold B;ring
 have g:c^32=G-a^32*s.q:=by unfold G;ring
 refine ⟨⟨_,_,_,e,j,k,d⟩,by rwa[natDegree_pow] at i,?_,?_,?_⟩
 .rw[<-natDegree_pow,f]
  exact (natDegree_sub_le _ _).trans (max_le db ((natDegree_C_mul_le _ _).trans i))
 .rw[<-natDegree_pow,g]
  exact (natDegree_sub_le _ _).trans (max_le (gb.trans (Nat.le_add_right _ _))
   (natDegree_mul_le.trans (Nat.add_le_add i s.qd)))
 intro zw;have za:a^32=0:=by by_contra h;have:=ab h;rw[zw,natDegree_zero] at this;omega
 have zb:B=0:=by by_contra h;have:=bb h;rw[zw,natDegree_zero] at this;omega
 rw[za,zb,zero_mul,zero_mul,zero_add,zero_add] at d;rw[zb,za,mul_zero,sub_zero] at f;rw[<-d,zw,za,zero_mul,sub_zero] at g;exact ⟨eq_zero_of_pow_eq_zero za,eq_zero_of_pow_eq_zero f,eq_zero_of_pow_eq_zero g⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end UnitLevels67
section UnitRoot67
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma u3M (p q:F[X]):
 hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk];simp [Finset.sum_range_succ]
private lemma uvf (p:F[X]):derivative (p^2)=0:=by rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
private lemma uAEb (p:F[X]):hasseDeriv 2 (p^2)=(derivative p)^2:=by
 rw[pow_two,u3M,pow_two,mul_comm (hasseDeriv 2 p) p,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add]
lemma u0E (a:F[X]):derivative (a^32)=0:=by rw[show (32:ℕ)=16*2 by decide,pow_mul,uvf]
private lemma uAcq (a:F[X]):hasseDeriv 2 (a^32)=0:=by
 rw[show (32:ℕ)=(8*2)*2 by decide,pow_mul,uAEb,pow_mul,uvf]
 simp
private lemma uAnL {x:F} {u:F[X]}(a:(Polynomial.X-C x)^3∣u):
 u.eval x=0 /\ (derivative u).eval x=0 /\ (hasseDeriv 2 u).eval x=0:=by
 obtain ⟨p,rfl⟩:=a;rw[pow_succ,u3M,u3M,derivative_mul,derivative_mul,uvf];simp [eval_add,eval_mul]
lemma flat67 {a b c l:F[X]} {x:F}(f:(derivative l).eval x≠0)(g:(Polynomial.X-C x)^3∣a^32*l^2+b^32*l+c^32):
 a.eval x=0 /\ b.eval x=0 /\ c.eval x=0:=by
 obtain ⟨u,v,w⟩:=uAnL g
 simp only[map_add,derivative_mul,u0E,uvf,zero_mul,mul_zero,zero_add,
   add_zero,eval_mul,eval_pow] at v
 have d:b.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp v).resolve_right f)
 simp only[map_add,u3M,u0E,uAcq,uAEb,zero_mul,mul_zero,
   zero_add,add_zero,eval_add,eval_mul,eval_pow,d,zero_pow (by decide:(32:ℕ)≠0)] at w
 have e:a.eval x=0:=eq_zero_of_pow_eq_zero
   ((mul_eq_zero.mp w).resolve_right (pow_ne_zero _ f))
 simp only[eval_add,eval_mul,eval_pow,d,e,zero_pow (by decide:(32:ℕ)≠0),
    zero_mul,zero_add] at u
 exact ⟨e,d,eq_zero_of_pow_eq_zero u⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end UnitRoot67
section UnitThin67
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open ucw Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2](η:BF64 →+* F)
def rowY:List BF64:=[elt 0x2cac6141d5191de5,elt 0x4414664232f99958,elt 0x87de255194caaaea,elt 0xada45344012ef347,elt 0xd7fed88c1be3566e]
def rowH:List BF64:=[elt 0x144b5c30139c72cf,elt 0xba892c8281fe1791,elt 0x20399388855af087,elt 0x6618a4df3a24ef8e,elt 0x6e083eb69e0f641,elt 0x68c5efa377dbfcc1,elt 0x61d1281e41402fc7,elt 0xf84155a21e844293,elt 0x640fbac5859b3f72,elt 0x57240316b1bb3494,elt 0xfaa6f0e06e0ae43d,1]
def rowT:List BF64:=[elt 0xbd8ab229188cf512,elt 0x945f322ca281f4a1,elt 0xb22692e0a204c0de,elt 0xd0cec16343ebd674]
def rowZ:List BF64:=[elt 0x24a5fb4c0972fe86,elt 0xb7d2c1b617711f83,elt 0xd7222f5d782ad4ef]
private lemma splitH:high3=plus rowY (ucw.shift 5 rowH):=by decide +kernel
private lemma splitL:ucw.sq low3=plus (plus rowT (ucw.scale (elt 0x868c9dfc19b2e16a) low3)) (ucw.shift 5 [elt 0xd42c521c2183bd6]):=by decide +kernel
private lemma splitY:rowY=plus (plus (ucw.scale (elt 0x1a94b7371ee78d76) low3) (ucw.scale (elt 0x778fdd85517d7d3d) rowT)) rowZ:=by decide +kernel
lemma high67:linear η high3=linear η rowY+(linear η rowH)^32:=by
 unfold linear;rw[splitH,lplus,lshift]
 rfl
lemma degH67:(linear η rowH).natDegree=2048:=
 udv η rowH 11 (by decide) (by decide +kernel)
def unt:Shape (linear η low3) (linear η rowY) where
 t:=linear η rowT
 z:=linear η rowZ
 β:=η (elt 0x868c9dfc19b2e16a)
 γ:=η (elt 0x1a94b7371ee78d76)
 δ:=η (elt 0x778fdd85517d7d3d)
 q:=(linear η [elt 0xd42c521c2183bd6])^32
 dl:=udv η low3 4 (by decide) (by decide +kernel)
 dy:=udv η rowY 4 (by decide) (by decide +kernel)
 dt:=udv η rowT 3 (by decide) (by decide +kernel)
 dz:=udv η rowZ 2 (by decide) (by decide +kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 32 (ujC η _ 0 (by decide))
 low:=by
  unfold linear;rw[<-lsq,splitL,lplus,lplus,lscale,lshift]
  rfl
 high:=by
  unfold linear
  conv=>lhs;rw[splitY,lplus,lplus,lscale,lscale]
  rfl
lemma u0G (xs:List BF64):derivative (linear η xs)=C (η (atIndex xs 0)):=by
 cases xs with
 | nil=>simp [linear,ucw.leval,atIndex]
 | cons a as=>
  rw[uAA7,derivative_add,derivative_C_mul,derivative_X,derivative_expand];rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]
lemma u1v:∃ a:F,a≠0 /\ derivative (linear η low3)=C a:=
 ⟨_,(map_ne_zero η).mpr (show atIndex low3 0≠0 from by decide +kernel),u0G η _⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end EarlierProof
end UnitThin67
end ProofsLevelU73
