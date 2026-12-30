import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option Elab.async false
set_option linter.all false
section UnitJMass48
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP uAnt
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
lemma uD05 (h:K[X])(j i:ℕ)(b:0 < i)(c:i<2^j):(h^(2^j)).coeff i=0:=by
 have a:h = ∑ n∈h.support,monomial n (h.coeff n):=h.sum_monomial_eq.symm;rw[a,sum_pow_char_pow,finsetSum_coeff];apply Finset.sum_eq_zero;intro n _
 have ne:n*2^j≠i:=by
  by_cases z:n=0
  .simpa [z] using b.ne
  have:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero z);omega
 rw[monomial_pow,coeff_monomial];simp[Ne.symm ne]
private lemma low_degree (f a h:K[X])(j:ℕ)(o:j<=19)(k:allCoeffs f)(l:IsLinearized f)(b:0<a.natDegree/\a.natDegree<2^(j+2))(g:f=a+h^(2^(j+2))):a.natDegree=2^(j+1):=by
 have d (i:ℕ) (hi:0 < i) (hlt:i<2^(j+2)):f.coeff i=a.coeff i:=by
  rw[g,coeff_add,uD05 _ _ _ hi hlt,add_zero]
 apply le_antisymm
 .have c:f.coeff a.natDegree≠0:=by
   rw[d _ b.1 b.2];exact leadingCoeff_ne_zero.mpr (fun z=>b.1.ne' (by rw[z,natDegree_zero]))
  obtain ⟨n,hn⟩:=l _ c;have e:=b.2;rw[hn] at e ⊢;have m:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp e
  exact Nat.pow_le_pow_right (by decide) (by omega)
 .have c:=k (j+1) (by omega)
  rw[d _ (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))] at c
  exact le_natDegree_of_ne_zero c
lemma uABM (j:ℕ)(b:j<=19):∃ low high:K[X],
  low.natDegree=2^(j+1)/\high.derivative.natDegree<=0/\Ndom=low+high^(2^(j+2)):=by
 obtain ⟨low,high,lo,hi,d,split⟩:=usP (j+2) (by omega)
 have a:IsLinearized Ndom:=Eq.mp (congrArg IsLinearized upX)
  (uzT 21 le_rfl).1
 exact ⟨low,high,low_degree Ndom low high j b uCTp a ⟨lo,hi⟩ split,d,split⟩
private lemma uDcr (j:ℕ)(M c b a e source:K[X])(p:e≠0)(k:c.natDegree=2^(j+1))(l:M=c+b^(2^(j+2)))(q:source=M*e^(2^(j+2))+a^(2^(j+2))) :
  source.natDegree=max (2^(j+1)+2^(j+2)*e.natDegree)
   (2^(j+2)*(a+b*e).natDegree):=by
 let u:=c*e^(2^(j+2));let v:=(a+b*e)^(2^(j+2));have s:(2:ℕ)^(j+1)<2^(j+2):=Nat.pow_lt_pow_right (by decide) (by omega)
 have d:0<(2:ℕ)^(j+1):=by positivity
 have r:c≠0:=fun z=>d.ne (by rw[<- k,z,natDegree_zero])
 have f:u.natDegree=2^(j+1)+2^(j+2)*e.natDegree:=by
  unfold u;rw[natDegree_mul r (pow_ne_zero _ p),natDegree_pow,k]
 have g:v.natDegree=2^(j+2)*(a+b*e).natDegree:=natDegree_pow _ _
 have o:source=u+v:=by
  rw[q,l];unfold u v;rw[add_pow_char_pow _ _ 2 (j+2),mul_pow];ring
 have m:u.natDegree≠v.natDegree:=by
  intro h;have i:=congrArg (fun n:ℕ=>n%(2^(j+2))) h
  rw[f,g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s,Nat.mul_mod_right] at i;exact d.ne' i
 rw[o,<- f,<- g];rcases lt_or_gt_of_ne m with h|h
 .rw[natDegree_add_eq_right_of_natDegree_lt h,max_eq_right h.le]
 .rw[natDegree_add_eq_left_of_natDegree_lt h,max_eq_left h.le]
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uAA8 (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(c:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(j:ℕ)(a e:K[X])(f:A.secondG B=a ^ (2 ^ j))(d:B.den=e ^ (2 ^ j)) :
  j<=19:=by
 have b:=(A.uln B c width).2;rw[f,d,natDegree_pow,natDegree_pow] at b
 have g:2^j*(a.natDegree-e.natDegree)=524288:=by
  rw[Nat.mul_sub,b];omega
 have bound:(2:ℕ)^j<=2^19 :=
  Nat.le_of_dvd (by decide:0<524288) ⟨_,g.symm⟩
 exact (Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp bound
lemma u0d (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(a e:K[X])(n:A.secondG B=a ^ (2 ^ j))(g:B.den=e ^ (2 ^ j))(f d:K[X])(o:f.natDegree=2^(j+1))(k:Ndom=f+d^(2^(j+2))) :
  (alphaY (C A.eta) B.num B.den).natDegree =
   max (2*2^j+4*B.den.natDegree) (2^(j+2)*(a+d*e).natDegree):=by
 let H:=(2:ℕ) ^ j;let b:=alphaY (C A.eta) B.num B.den;let source:=(C A.gamma) ^ 4*b;have en:e≠0:=fun z=>B.den_ne (by rw[g,z,zero_pow (by positivity)])
 have l:b≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have r:source.natDegree=b.natDegree:=by
  unfold source;rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) l,natDegree_pow,natDegree_C];omega
 have h:(2:ℕ) ^ (j+2)=H*4:=by
  unfold H;rw[pow_add]
  rfl
 have m:source=Ndom*e ^ (2 ^ (j+2))+a ^ (2 ^ (j+2)):=by
  have i:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator;rw[n,g,<- pow_mul,<- pow_mul,<- h] at i;linear_combination -i-(a ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 have deg:=uDcr j Ndom f d a e source en o k m
 have de:2^(j+1)+2^(j+2)*e.natDegree=2*2^j+4*B.den.natDegree:=by
  rw[g,natDegree_pow,pow_succ,h];unfold H;ring
 rw[r,de] at deg;exact deg
end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 500000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
lemma uAjF {D:ubN}(x:L) :
  uem D x <= ucY D x:=by unfold uem ucY;by_cases h:x∈ui8 D;{obtain ⟨i,hi,hx⟩:=Finset.mem_map.mp h;have a:D.k i=1:=(Finset.mem_filter.mp hi).2;rw[ite_eq_left h,ite_eq_left];exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hx⟩};{rw[ite_eq_right h];split<;>decide}
lemma uAEx (x:L)(P:K[X])(d:P.natDegree=0) :
  ord x (ext (planeMap P))=0:=by rw[ucj];have h:=(sum_rootMultiplicity_le_natDegree (W:=P.map jK) {x}).trans natDegree_map_le;rw[Finset.sum_singleton,d] at h;omega
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
def Mass (G U:K[X])(a:Finset L):ℤ :=
 ∑ x∈a,if 0<ord x (ext (planeMap G)) then ord x (ext (planeMap U)) else 0
def Witness (S:Source K)(B:ℕ):Prop :=
 ∃ (r:ℕ),0< r/\∃ q:L[X],q≠0/\q.natDegree<(B+1)*r /\
  ∀ x:L,(S.J.map jK).eval x=0 -> (S.U.map jK).eval x=0 -> r<= q.rootMultiplicity x
variable {S:Source K} {P D:ℕ} {h l p:K[X]}
lemma Frame.witness (f:Frame S P D h l p) {B:ℕ}(a:Cut S B) :
  Witness S B:=by
 obtain ⟨r,rp,q,qn,qd,eq⟩:=a;have ne:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn;refine ⟨r,rp,q.map jK,ne,natDegree_map_le.trans_lt qd,?_⟩;intro x hx hy
 have b:(S.e.map jK).eval x≠0:=by
  intro z;obtain ⟨u,v,w⟩:=f.red;have wz:=congrArg (fun A:K[X]=>(A.map jK).eval x) w
  simp[hx,z] at wz
 exact (le_rootMultiplicity_iff ne).mpr (Universal.mul S r q eq jK x hx hy b)
lemma Frame.single {xs h:List BF64}(f:Frame S P D (linear emb xs) (linear emb h) p)(k:S.e.natDegree=0)(s:p.natDegree=0)(o:∀ x:L,leval ((jK).comp emb) h x=0 -> leval ((jK).comp emb) xs x=0 -> x=0) :
  Witness S 1:=by
 let g (x:L):=(S.J.map jK).eval x=0/\(S.U.map jK).eval x=0
 by_cases l:∃ x:L,g x
 .obtain ⟨x,hx⟩:=l
  obtain ⟨q,dq,_,_,hv,hu⟩:=normalize f k;obtain ⟨b,hb⟩:=natDegree_eq_zero.mp (show q.natDegree=0 by omega)
  rw[<-hb] at hv hu
  have unit (y:L) (hy:g y):IsUnit (S.e.eval₂ jK y):=by
   obtain ⟨d,hd⟩:=natDegree_eq_zero.mp k;have r:d≠0:=by intro z;apply f.en;rw[<-hd,z,map_zero]
   rw[<-hd,eval₂_C];exact (isUnit_iff_ne_zero.mpr r).map jK
  have i (y:L) (hy:g y) :
    leval ((jK).comp emb) h y= -jK b ^ P/\leval ((jK).comp emb) xs y= -jK b:=by
   have m:S.J.eval₂ jK y=0:=by rw[<-eval_map];exact hy.1
   have uz:S.U.eval₂ jK y=0:=by rw[<-eval_map];exact hy.2
   have a:=hu L jK y 0 (by simp) m uz (unit y hy)
   have c:=hv L jK y 0 (by simp) m uz (unit y hy)
   simp only[add_zero,map_add,map_pow,eval₂RingHom] at a c;constructor
   .apply eq_neg_of_add_eq_zero_left
    rw[<-u0T];simpa using a
   .apply eq_neg_of_add_eq_zero_left
    rw[<-u0T];simpa using c
  have n:(Polynomial.X:L[X])-C x≠0:=X_sub_C_ne_zero _;refine ⟨1,by decide,Polynomial.X-C x,n,by rw[natDegree_X_sub_C];decide,?_⟩
  intro y jy uy;have a:=i x hx;have j:=i y ⟨jy,uy⟩
  have zero:x+y=0:=by
   apply o
   .rw[ladd,a.1,j.1,CharTwo.add_self_eq_zero]
   rw[ladd,a.2,j.2,CharTwo.add_self_eq_zero]
  have eq:y=x:=by
   have e:=eq_neg_of_add_eq_zero_left (by rw[add_comm];exact zero:y+x=0)
   simpa only[CharTwo.neg_eq] using e
  rw[eq,le_rootMultiplicity_iff n,pow_one]
 refine ⟨1,by decide,1,one_ne_zero,by rw[natDegree_one];decide,?_⟩
 exact fun x hx hy=>(l ⟨x,hx,hy⟩).elim
lemma Frame.bound (f:Frame S P D h l p)(j:ℕ)(U:K[X])(d:U.Separable)(γ:K)(g:S.U=C γ*U) {B:ℕ}(w:Witness S B)(a:Finset L):Mass (S.J^(2^j)) U a<=(B:ℤ):=by
 obtain ⟨r,rp,q,qn,qd,cut⟩:=w
 have cap:(r:ℤ)*Mass (S.J^(2^j)) U a<=(q.natDegree:ℤ):=by
  unfold Mass;rw[Finset.mul_sum];apply le_trans (b:=∑ x∈a,((q.rootMultiplicity x):ℤ))
  .apply Finset.sum_le_sum
   intro x _;rw[ucj,ucj]
   split
   .next pos =>
     have e:0<((S.J ^ (2^j)).map jK).rootMultiplicity x:=by omega
     have c:(((S.J ^ (2^j)).map jK).eval x)=0 :=
      (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
       (pow_ne_zero _ f.jn))).mp e
     rw[Polynomial.map_pow,eval_pow] at c
     have k:(S.J.map jK).eval x=0:=by
      by_contra ne
      exact (pow_ne_zero _ ne) c
     by_cases i:0<(U.map jK).rootMultiplicity x
     .have m:(U.map jK).eval x=0 :=
       (rootMultiplicity_pos (d.map (f:=jK)).ne_zero).mp i
      have up:=cut x k (by simp[g,m])
      have n:=rootMultiplicity_le_one_of_separable (d.map (f:=jK)) x;rw[show (U.map jK).rootMultiplicity x=1 by omega]
      simpa using (Int.ofNat_le.mpr up)
     rw[show (U.map jK).rootMultiplicity x=0 by omega]
     simp
   simp
  .exact_mod_cast sum_rootMultiplicity_le_natDegree (W:=q) a
 have upper:(q.natDegree:ℤ)<((B:ℤ)+1)*r:=by exact_mod_cast qd
 by_contra! h
 have h1:(B:ℤ)+1<=Mass (S.J^(2^j)) U a:=by omega
 linarith only[cap,upper,mul_le_mul_of_nonneg_left h1 (show 0<=(r:ℤ) by omega)]
end
section
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private lemma uDKS {F:Type*} [Field F] {u:F[X]} {g:F}(h:u.Separable)(a:g≠0) : (C g*u).Separable:=by apply Separable.of_mul_right (f:=C (g⁻¹));rw[<-mul_assoc,<-map_mul,inv_mul_cancel₀ a,map_one,one_mul];exact h
set_option maxHeartbeats 2600000 in
lemma uAHP (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(jn:J≠0)(en:e≠0)(k:A.secondG B=J^(2^j))(i:B.den=e^(2^j))(num:2^j*J.natDegree=524288+B.den.natDegree)(o:Finset L)(d b:List BF64)(h:ℕ)(hD:2^j*h=524288)(ld:(linear emb d).natDegree=2^(j+1))(t:Ndom=linear emb d+(linear emb b)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) h (linear emb b) (linear emb d) a /\
   S.J=J /\ S.U=C (A.gamma^4)*U /\
   S.U.natDegree=U.natDegree/\S.U.Separable/\B.den.natDegree=2^j*S.e.natDegree /\
   ∀ M:ℕ,Witness S M -> Mass (A.secondG B) U o<=(M:ℤ):=by
 intro U;let a:=J+linear emb b*e;let g:=A.gamma^4;let V:=C g*U;let S:Source K:=⟨e,J,V,2^(j+2)⟩;have m:U.Separable:=uic (c:=C A.eta) B.coprime;have l:g≠0:=pow_ne_zero _ A.gamma_ne;have un:V≠0:=mul_ne_zero (C_ne_zero.mpr l) m.ne_zero;have y:V.natDegree=U.natDegree:=natDegree_C_mul l;have de:B.den.natDegree=2^j*e.natDegree:=by rw[i,natDegree_pow]
 have jd:J.natDegree=e.natDegree+h:=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
  rw[num,Nat.mul_add,hD,de,Nat.add_comm]
 have w:IsCoprime J e:=by
  have x:=A.u8l B;rw[k,i] at x;exact (IsCoprime.pow_iff (by positivity) (by positivity)).mp x
 have f:V=Ndom*e^(2^(j+2))+J^(2^(j+2)):=by
  have f:Ndom*B.den ^ 4=(C A.gamma)^4*U+(A.secondG B)^4:=B.locator;rw[k,i,<- pow_mul,<- pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw[pow_add];rfl] at f
  unfold V g;rw[map_pow];linear_combination -f-J ^ (2 ^ (j+2))*CharTwo.two_eq_zero (R:=K[X])
 have aa:IsCoprime V (e^(2^(j+2))):=by
  have r:IsCoprime (J^(2^(j+2))) (e^(2^(j+2))):=w.pow;obtain ⟨u,v,eq⟩:=r;refine ⟨u,v-u*Ndom,?_⟩;rw[f];linear_combination eq
 have ej:J=linear emb b*e+a:=by
  unfold a;linear_combination -(linear emb b*e)*CharTwo.two_eq_zero (R:=K[X])
 have eu:V=linear emb d*e^(2^(j+2))+a^(2^(j+2)):=by
  unfold a;rw[f,t,add_pow_char_pow _ _ 2,mul_pow];ring
 have du:V.natDegree=max (2^(j+2)*e.natDegree+2^(j+2)/2) (2^(j+2)*a.natDegree):=by
  have dx:=A.u0d B j J e k i (linear emb d) (linear emb b) ld t;rw[y];change (alphaY (C A.eta) B.num B.den).natDegree=_
  rw[dx,de,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have n:Frame S (2^(j+2)) h (linear emb b) (linear emb d) a :=
  ⟨rfl,⟨j+2,rfl⟩,jn,en,un,w,aa,add_linear _ _,add_linear _ _,ej,eu,jd,du⟩
 have z:V.Separable:=uDKS m l;refine ⟨S,a,n,rfl,rfl,y,z,de,?_⟩;intro M hm;rw[k];exact n.bound j U m g rfl hm o
lemma urb (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(n:J≠0)(k:e≠0)(l:A.secondG B=J^(2^j))(i:B.den=e^(2^j))(num:2^j*J.natDegree=524288+B.den.natDegree)(g:Finset L)(b d:List BF64)(c:ℕ)(m:2^j*c=524288)(o:(linear emb b).natDegree=2^(j+1))(h:Ndom=linear emb b+(linear emb d)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) c (linear emb d) (linear emb b) a /\
   S.U.natDegree=U.natDegree/\S.U.Separable/\B.den.natDegree=2^j*S.e.natDegree /\
   ∀ M:ℕ,Witness S M -> Mass (A.secondG B) U g<=(M:ℤ):=by
 intro U
 obtain ⟨S,a,f,_,_,dy,sep,de,bound⟩:=
   uAHP A B j J e n k l i num g b d c m o h
 exact ⟨S,a,f,dy,sep,de,bound⟩
lemma prepare (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(r:J≠0)(l:e≠0)(n:A.secondG B=J^(2^j))(k:B.den=e^(2^j))(num:2^j*J.natDegree=524288+B.den.natDegree)(g:Finset L)(b f:List BF64)(c:ℕ)(o:2^j*c=524288)(t:(linear emb b).natDegree=2^(j+1))(i:Ndom=linear emb b+(linear emb f)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) c (linear emb f) (linear emb b) a /\
   S.U.natDegree=U.natDegree/\B.den.natDegree=2^j*S.e.natDegree /\
   ∀ M:ℕ,Witness S M -> Mass (A.secondG B) U g<=(M:ℤ):=by intro U;obtain ⟨S,a,h,d,_,v,m⟩:=urb A B j J e r l n k num g b f c o t i;exact ⟨S,a,h,d,v,m⟩
end
section
structure Caps (H z y m:ℤ):Prop where
 level32:H=32->y<=15104->3*m<=17408+y
 level64:H=64->y<=7808->3*m<=8448+y
 level128:H=128->(y<=4096/\100*m<=43000+59*y)\/4352<= y
 level256:H=256 ->
  (y=512/\z=0/\m<=1)\/(y=1024/\z=0/\m<=128) \/
  (y=1536/\z=256/\m<=480)\/(y=2048/\m<=880) \/
  (y=2560/\z=512/\m<=1600)\/3072<= y
 level512:H=512 ->
  (y=1024/\z=0/\m<=1)\/(y=2048/\z=0/\m<=256)\/3072<= y
 level1024:H=1024->(y=2048/\z=0/\m<=1)\/4096<= y
 pow:1024< H->2048<= H
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private lemma pow_eq (j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
lemma caps (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(k:J≠0)(g:e≠0)(i:A.secondG B=J^(2^j))(d:B.den=e^(2^j))(num:2^j*J.natDegree=524288+B.den.natDegree)(b:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U b):=by
 intro U;constructor
 .intro c
  have h5:j=5:=pow_eq _ 5 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e k g i d num b low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have l:=f.top;intro h;have:=bound _ (f.witness (f.cap32 (by omega)))
  omega
 .intro c
  have h6:j=6:=pow_eq _ 6 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e k g i d num b low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have l:=f.top;intro h;have:=bound _ (f.witness (f.cap64 (by omega)))
  omega
 .intro c
  have h7:j=7:=pow_eq _ 7 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e k g i d num b low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have l:=f.top
  by_cases h:S.U.natDegree<=4096
  .have:=bound _ (f.witness (cap128 emb f h))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 .intro c
  have h8:j=8:=pow_eq _ 8 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 8 J e k g i d num b low8 high8 2048
   (by decide) (udv emb low8 9 u4D.1 u4D.2) split8
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have l:=f.top
  by_cases h:S.U.natDegree=512
  .have:=bound _ (f.single (by omega) (by omega) (uA0A _))
   exact Or.inl (by omega)
  right
  by_cases h1:S.U.natDegree=1024
  .have:=bound _ (f.witness (rank81 emb f (by omega) (by omega)))
   exact Or.inl (by omega)
  right
  by_cases h2:S.U.natDegree=1536
  .obtain ⟨de,cut⟩:=uBW3 emb f h2
   have:=bound _ (f.witness cut);exact Or.inl (by omega)
  right
  by_cases h3:S.U.natDegree=2048
  .have:=bound _ (f.witness (uBW4 emb f h3))
   exact Or.inl (by omega)
  right
  by_cases h4:S.U.natDegree=2560
  .obtain ⟨de,cut⟩:=uBW5 emb f h4
   have:=bound _ (f.witness cut);exact Or.inl (by omega)
  exact Or.inr (by omega)
 .intro c
  have h9:j=9:=pow_eq _ 9 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 9 J e k g i d num b low9 high9 1024
   (by decide) (udv emb low9 10 u4E.1 u4E.2) split9
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have l:=f.top
  by_cases h:S.U.natDegree=1024
  .have:=bound _ (f.single (by omega) (by omega) (uA0B _))
   exact Or.inl (by omega)
  right
  by_cases h1:S.U.natDegree=2048
  .have:=bound _ (f.witness (rank91 emb f (by omega) (by omega)))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 .intro c
  have h10:j=10:=pow_eq _ 10 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 10 J e k g i d num b low10 high10 512
   (by decide) (udv emb low10 11 (by decide) (by decide +kernel)) uBOD
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have l:=f.top
  by_cases h:S.U.natDegree=2048
  .have:=bound _ (f.single (by omega) (by omega) (uCOS _))
   exact Or.inl (by omega)
  exact Or.inr (by omega)
 .intro hi
  have m:11<= j:=by
   by_contra! h
   have up:(2:ℕ)^j<=1024:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show j<=10 by omega)
   omega
  exact_mod_cast (show 2048<=(2:ℕ)^j from Nat.pow_le_pow_right (by decide:0<(2:ℕ)) m)
end
section
section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
private lemma u1B (f:Frame S 256 8192 a b p)(d:S.e.natDegree<=32)(dt:S.U.natDegree=256*S.e.natDegree+128):
  Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top;have c:S.e.natDegree+max S.e.natDegree p.natDegree<=64:=by lia
 obtain ⟨u,v⟩:=f.axes rfl dt c
 apply grid u v (flat S) 3 31 0 127 51 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>lia
 .lia
 .decide
private lemma long46 (f:Frame S 256 8192 a b p)(n:7808< S.U.natDegree)(upper:8*S.U.natDegree<65536+64*S.e.natDegree)(dt:S.U.natDegree=256*p.natDegree):
  Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top;let T:=S.U.natDegree-256*S.e.natDegree;have h:S.e.natDegree+max S.e.natDegree p.natDegree<=63:=by omega
 have m:256<= T:=by unfold T;omega
 have l:T<=7936:=by unfold T;omega
 have g:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
 obtain ⟨u,v⟩:=f.axes rfl g h
 apply grid u v (flat S) 1 1 0 192 3 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have d:j.val=0\/j.val=1:=by omega
  have c:j'.val=0\/j'.val=1:=by omega
  rcases d with d|d<;>rcases c with c|c <;>
   simp only[d,c,zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
private lemma uAqB (f:Frame S 256 8192 a b p)(upper:8*S.U.natDegree<65536+64*S.e.natDegree):
  S.U.natDegree<=8320/\Cut S ((8448+S.U.natDegree)/3):=by have t:=f.top;refine ⟨by omega,?_⟩;by_cases c:S.U.natDegree<=7808;{exact f.cap64 c};by_cases dt:S.U.natDegree=256*S.e.natDegree+128;{exact u1B f (by omega) dt};exact long46 f (by omega) upper (by omega)
private lemma uBW2 (f:Frame S 512 4096 a b p)(dt:S.U.natDegree=4352):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top;have d:S.e.natDegree+max S.e.natDegree p.natDegree<=16:=by lia
 have c:S.U.natDegree=512*S.e.natDegree+256:=by lia
 obtain ⟨u,v⟩:=f.axes rfl c d
 apply grid u v (flat S) 1 3 0 127 7 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>lia
 .lia
 .decide
private lemma uBW6 (f:Frame S 128 16384 a b p)(y:S.U.natDegree<=15744):
  Cut S ((17408+S.U.natDegree)/3):=by
 by_cases c:S.U.natDegree<=15104
 .exact f.cap32 c
 have t:=f.top;have j:=f.jd
 exact f.smallSquare (S.e.natDegree+123) (3*(S.e.natDegree+123)) _
  (by lia) (by lia) (by lia) (by decide) (by lia) (by lia)
private lemma uDLy (f:Frame S 256 8192 a b p)(d:S.e.natDegree<=33)(dt:S.U.natDegree=256*S.e.natDegree+128):
  Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top;have c:S.e.natDegree+max S.e.natDegree p.natDegree<=66:=by lia
 obtain ⟨u,v⟩:=f.axes rfl dt c
 apply grid u v (flat S) 7 63 0 127 111 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>lia
 .lia
 .decide
private lemma long50 (f:Frame S 256 8192 a b p)(dt:S.U.natDegree=8448)(n:2<=S.e.natDegree):
  Cut S ((8448+S.U.natDegree)/3):=by
 have t:=f.top;let T:=S.U.natDegree-256*S.e.natDegree;have h:S.e.natDegree+max S.e.natDegree p.natDegree<=65:=by omega
 have m:256<= T:=by unfold T;omega
 have l:T<=7936:=by unfold T;omega
 have g:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
 obtain ⟨u,v⟩:=f.axes rfl g h
 apply grid u v (flat S) 1 1 0 198 3 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have d:j.val=0\/j.val=1:=by omega
  have c:j'.val=0\/j'.val=1:=by omega
  rcases d with d|d<;>rcases c with c|c <;>
   simp only[d,c,zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
private lemma uBW7 (f:Frame S 256 8192 a b p)(c:67*S.U.natDegree<548864+16*(64*S.e.natDegree)):
  S.U.natDegree<=8576/\Cut S ((8448+S.U.natDegree)/3):=by have t:=f.top;refine ⟨by lia,?_⟩;by_cases upper:8*S.U.natDegree<65536+64*S.e.natDegree;{exact (uAqB f upper).2};by_cases dt:S.U.natDegree=256*S.e.natDegree+128;{exact uDLy f (by lia) dt};exact long50 f (by lia) (by lia)
end NewGrid
structure Caps46 (H z y m:ℤ):Prop extends Caps H z y m where
 level64_46:H=64->(y<=8320/\3*m<=8448+y)\/65536+z<=8*y
 level128_46:H=128->(y<=4352/\100*m<=43000+59*y)\/4608<= y
 level32_50:H=32->(y<=15744/\3*m<=17408+y)\/15808<= y
 level64_50:H=64->(y<=8576/\3*m<=8448+y)\/548864+16*z<=67*y
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private lemma uAWP (j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
lemma caps46 (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(k:J≠0)(g:e≠0)(i:A.secondG B=J^(2^j))(d:B.den=e^(2^j))(num:2^j*J.natDegree=524288+B.den.natDegree)(b:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps46 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U b):=by
 intro U;refine ⟨caps A B j J e k g i d num b,?_,?_,?_,?_⟩
 .intro c
  have h6:j=6:=uAWP _ 6 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e k g i d num b low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound
  by_cases l:65536+B.den.natDegree<=8*U.natDegree
  .exact .inr (by omega)
  obtain ⟨upper,cut⟩:=uAqB f (by omega)
  have:=bound _ (f.witness cut);exact .inl (by omega)
 .intro c
  have h7:j=7:=uAWP _ 7 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 7 J e k g i d num b low7 high7 4096
   (by decide) (udv emb low7 8 uqC.1 uqC.2) split7
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*a.natDegree):=f.top
  by_cases h:S.U.natDegree<=4096
  .have:=bound _ (f.witness (cap128 emb f h))
   exact .inl (by omega)
  by_cases h1:S.U.natDegree=4352
  .have:=bound _ (f.witness (uBW2 f h1))
   exact .inl (by omega)
  exact .inr (by omega)
 .intro c
  have h5:j=5:=uAWP _ 5 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e k g i d num b low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases m:S.U.natDegree<=15744
  .have:=bound _ (f.witness (uBW6 f m))
   exact .inl (by omega)
  exact .inr (by omega)
 .intro c
  have h6:j=6:=uAWP _ 6 c;subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e k g i d num b low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy;change B.den.natDegree=64*S.e.natDegree at dz;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound
  by_cases l:548864+16*B.den.natDegree<=67*U.natDegree
  .exact .inr (by omega)
  obtain ⟨upper,cut⟩:=uBW7 f (by omega)
  have:=bound _ (f.witness cut);exact .inl (by omega)
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
variable [CharP F 2] (η:BF64 →+* F)
local notation "Lo" => (linear η low7)
local notation "Hi" => (linear η high7)
end NewGrid
structure Caps48 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level128_48:H=128->(y<=2048/\5*m<=4100+y)\/(2304<= y/\5*m<=500+3*y) \/
  (3584<= y/\100*m<=43000+59*y)\/4608<= y
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJMass48
section UnitJGrid53
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 2400000
section
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]}
def uxX (S:Source F)(P r:ℕ)(h:F[X])(η:BF64 →+* F)(w:List BF64)(v:ℕ):Prop:=
 ∃ q g:F[X],Packed S 0 (r*S.ℓ) 0 q /\
  Pattern P (denom S r) (denom S r*h+q) g/\readVec η 5 w g=1 /\
  (denom S r*h+q).natDegree<=(denom S r).natDegree+v
variable {η:BF64 →+* F} {w:List BF64}
lemma Frame.uDeA (f:Frame S P D h l p)(sh:Sparse h)(a:h.natDegree<=D)(id:readVec η 5 w h=1)(r:ℕ):uxX S P r h η w D:=by
 have z:Packed S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.denom_pack r).scale 0
 refine ⟨0,h,z,by simpa using f.pattern sh r,id,?_⟩
 rw[add_zero];exact natDegree_mul_le.trans (Nat.add_le_add_left a _)
lemma Frame.uAWj (f:Frame S P D h l p)(c:Sparse l) {T v:ℕ}(dt:S.U.natDegree=P*S.e.natDegree+T)(i:ℕ)(b:2^i<= r)(k:readVec η 5 w (l^(2^i))=0)(u:ℕ)(o:uxX S P r h η w v)(t:v=2^i*T)(s:0< v)(n: ∀ m:ℕ,u < m→m<v -> ¬P∣m/\¬∃ j,m=2^j):
  uxX S P r h η w u:=by obtain ⟨q,g,z,pt,rd,d⟩:=o;obtain ⟨a,da⟩:=pt.cancel (f.jet_pattern c i r b) u v d (by rw[t,f.jet_deg dt b]) s n;let Q:=jet S r (2^i);refine ⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.jet_pack b).scale a),?_,?_,?_⟩;{rw[<-add_assoc];exact pt.add ((f.jet_pattern c i r b).scale a)};{rw[read_add,rd,read_scale,k,mul_zero,add_zero]};rw[<-add_assoc];exact da
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]} {η:BF64 →+* F} {w:List BF64}
lemma Frame.uATQ (f:Frame S P D h l p) {d c v:ℕ}(j:S.e.natDegree=d)(cc:d+max d p.natDegree<= c)(pd:p.natDegree<32)(len:2^(5+w.length)<= P)(x:uxX S P r h η w v):
  ∃ T:ℕ,32<= T/\T<= v/\uxX S P r h η w T/\Axis S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=x;let E:=denom S r;let H:=E*h+q;have en:E≠0:=denom_ne S r f.en;have de:E.natDegree=r*(P*d):=by unfold E;rw[denom_deg,f.len,j]
 have t:E.natDegree+32<= H.natDegree:=by
  by_contra! sm
  have n:readVec η 5 w g=readVec η 5 w 0:=by
   apply read_agree;intro i lo hi;have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi).trans_le len
   have np: ¬P∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have ll:32<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
   have top:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have c0:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ np).symm.trans top;rw[coeff_zero];exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,read_zero] at n;exact one_ne_zero n
 let T:=H.natDegree-E.natDegree;have o:H.natDegree=E.natDegree+T:=by unfold T;omega
 have aa:32<= T:=by omega
 have y:T<= v:=by change H.natDegree<= E.natDegree+v at dg;omega
 have hn:H≠0:=by intro z;rw[z,natDegree_zero] at t;omega
 obtain ⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa[j])
 have base:Packed S 1 (r*P) c (S.e*E):=by
  simpa only[add_zero,zero_add,f.len] using b.mul (f.denom_pack r)
 have s:Packed S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only[add_zero,zero_add,f.len] using (a.mul (f.denom_pack r)).add (b.mul z)
 have top:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have id:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have k:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en hn,o,j,de,add_assoc]
  have lt:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[k,de];omega)
  rw[id,natDegree_add_eq_left_of_natDegree_lt lt,k]
 have nz:S.J*E+S.e*q≠0:=by intro ht;rw[ht,natDegree_zero] at top;omega
 exact ⟨T,aa,y,⟨q,g,z,pt,rd,o.le⟩,⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,j,de],base⟩,⟨_,nz,top,s⟩⟩
lemma uxX.skip {u v:ℕ}(a:uxX S P r h η w u)(k:ℕ)(c:u<v)(b: ∀ i:ℕ,k < i→i<v -> ¬P∣i/\¬∃ j,i=2^j):
  uxX S P r h η w k:=by obtain ⟨q,g,z,pt,rd,dg⟩:=a;exact ⟨q,g,z,pt,rd,pt.skip k v (by omega) b⟩
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
private def vec6:List BF64:=[elt 0x7f884cd63ff20d86,elt 0x7e380735f3ce062d,elt 0x353bfe9e2dd8a3ea]
private lemma hi6:readVec η 5 vec6 (linear η high6)=1:=by rw[ui0,show dot 5 vec6 high6=1 by decide +kernel,map_one]
private lemma lo6_0:readVec η 5 vec6 ((linear η low6)^(2^0))=0:=by rw[ujc,ui0,show dot 5 vec6 (shift 0 low6)=0 by decide +kernel,map_zero]
private lemma lo6_1:readVec η 5 vec6 ((linear η low6)^(2^1))=0:=by rw[ujc,ui0,show dot 5 vec6 (shift 1 low6)=0 by decide +kernel,map_zero]
private def uASH:List BF64:=[elt 0x128e8bcfcc2329b2,elt 0xe818f5e690631e6b]
private lemma bigHi6:readVec η 6 uASH (linear η high6)=1:=by rw[ui0,show dot 6 uASH high6=1 by decide +kernel,map_one]
private lemma uBVP:readVec η 6 uASH ((linear η low6)^(2^0))=0:=by rw[ujc,ui0,show dot 6 uASH (shift 0 low6)=0 by decide +kernel,map_zero]
private def vec7:List BF64:=[elt 0xe33edb103eeeb19,elt 0x828d3188cdc1acc8,elt 0x6c57dd7aebcdd458,elt 0x210f04cf945c592d]
private lemma hi7:readVec η 5 vec7 (linear η high7)=1:=by rw[ui0,show dot 5 vec7 high7=1 by decide +kernel,map_one]
private lemma lo7_0:readVec η 5 vec7 ((linear η low7)^(2^0))=0:=by rw[ujc,ui0,show dot 5 vec7 (shift 0 low7)=0 by decide +kernel,map_zero]
private lemma lo7_1:readVec η 5 vec7 ((linear η low7)^(2^1))=0:=by rw[ujc,ui0,show dot 5 vec7 (shift 1 low7)=0 by decide +kernel,map_zero]
private lemma lo7_2:readVec η 5 vec7 ((linear η low7)^(2^2))=0:=by rw[ujc,ui0,show dot 5 vec7 (shift 2 low7)=0 by decide +kernel,map_zero]
lemma step6 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  {d c:ℕ}(g:S.e.natDegree=d)(b:d+max d p.natDegree<= c)(h:p.natDegree<32)(dt:S.U.natDegree=256*S.e.natDegree+4096):
  ∃ V:ℕ,32<= V/\(V<=3840\/4352<=V/\V<=7936)/\Axis S 1 (2*256) c (d+2*(256*d)) V:=by
 have n:(linear η high6).natDegree<=8192:=ujC η high6 13 (by decide)
 have st:=f.uDeA (ueW η high6) n (hi6 η) 2
 have k:=f.uAWj (ueW η low6) dt 1 (by decide)
  (lo6_1 η) 7936 st (by decide) (by decide) (by
   intro m lo hi;exact ⟨by lia,power_gap 12 m (by omega) hi⟩)
 by_cases i:uxX S 256 2 (linear η high6) η vec6 4096
 .have j:=f.uAWj (ueW η low6) dt 0 (by decide)
   (lo6_0 η) 3840 i (by decide) (by decide) (by
    intro m lo hi;exact ⟨by lia,power_gap 11 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.uATQ g b h (by decide) j
  exact ⟨V,l,Or.inl u,a⟩
 obtain ⟨V,l,u,off,a⟩:=f.uATQ g b h (by decide) k
 refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! hV
 exact i (off.skip 4096 hV (by
  intro m lo hi;exact ⟨by lia,power_gap 12 m lo (by omega)⟩))
lemma uBOU (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
  {d c:ℕ}(h:S.e.natDegree=d)(g:d+max d p.natDegree<= c)(j:p.natDegree<64)(dt:S.U.natDegree=256*S.e.natDegree+8192):
  ∃ V:ℕ,64<= V/\V<=7936/\Axis S 1 256 c (d+256*d) V:=by
 have i:(linear η high6).natDegree<=8192:=ujC η high6 13 (by decide)
 have k:=f.start (ueW η high6) i (bigHi6 η) 1
 have b:=f.reduce (ueW η low6) dt 0 (by decide)
  (uBVP η) 7936 k (by decide) (by decide) (by
   intro m lo hi;exact ⟨by omega,power_gap 12 m (by omega) hi⟩)
 simpa using (show ∃ V:ℕ,64<= V/\V<=7936/\Axis S 1 (1*256) c (d+1*(256*d)) V from by
  obtain ⟨V,l,u,_,a⟩:=f.finish h g j (by decide) b
  exact ⟨V,l,u,a⟩)
private lemma uAdA {x y u v n:ℕ}(a:u<n)(b:v<n)(c:x*n+u=y*n+v):x=y/\u=v:=by
 have e:x=y:=by
  rcases lt_trichotomy x y with l|e|g
  .have h:=Nat.mul_le_mul_right n (show x+1<=y by omega)
   rw[Nat.add_mul,one_mul] at h;omega
  .exact e
  have h:=Nat.mul_le_mul_right n (show y+1<=x by omega)
  rw[Nat.add_mul,one_mul] at h;omega
 rw[e] at c;exact ⟨e,by omega⟩
private lemma sep52 {m n l k D T V:ℕ}(s₁:k<V)(s₂:l*V+k<T)(b:n*T+l*V+k<D):
  Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1) =>
   z.1.val*D+z.2.1.val*T+z.2.2.1.val*V+z.2.2.2.val):=by rintro ⟨i,j,a,x⟩ ⟨i',j',a',x'⟩ eq;dsimp only at eq;have e:=Nat.mul_le_mul_right V (show a.val<=l by omega);have c:=Nat.mul_le_mul_right V (show a'.val<=l by omega);have f:=Nat.mul_le_mul_right T (show j.val<=n by omega);have d:=Nat.mul_le_mul_right T (show j'.val<=n by omega);simp only[Nat.add_assoc] at eq;obtain ⟨ei,ej⟩:=uAdA (by omega) (by omega) eq;obtain ⟨ej,ea⟩:=uAdA (by omega) (by omega) ej;obtain ⟨ea,ex⟩:=uAdA (by omega) (by omega) ea;ext<;>dsimp only<;>omega
lemma uC83 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)(limit:S.U.natDegree<=6528):Cut S ((3*S.U.natDegree+11880-64*S.e.natDegree)/6):=by
 have t:=f.top;have n:S.e.natDegree+max S.e.natDegree p.natDegree<=50:=by omega
 by_cases dt:S.U.natDegree=256*S.e.natDegree+128
 .obtain ⟨u,v⟩:=f.axes rfl dt n
  apply grid u v (flat S) 7 63 0 127 137 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases m:S.U.natDegree=256*S.e.natDegree+4096
 .by_cases big:3<=S.e.natDegree
  .let c:=S.e.natDegree+p.natDegree
   apply f.smallSquare c (3*c) _ (by unfold c;omega) (by unfold c;omega)
    (by rw[f.jd];unfold c;omega) (by decide) (by rw[f.jd];unfold c;omega) (by omega)
  have l:S.e.natDegree+max S.e.natDegree p.natDegree<=20:=by omega
  obtain ⟨u,v⟩:=f.axes rfl m l;obtain ⟨V,lV,uV,w⟩:=step6 η f rfl l (by omega) m
  by_cases sm:V<=255
  .apply grid u v w 1 1 5 31 5 _ (by decide) (by rw[f.len];decide)
    (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
  apply grid u v w 1 1 1 255 6 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have h:k.val=0\/k.val=1:=by omega
   have g:k'.val=0\/k'.val=1:=by omega
   rcases h with h|h<;>rcases g with g|g <;>
    simp only[h,g] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 let a:=S.U.natDegree-256*S.e.natDegree;have o:S.U.natDegree=256*S.e.natDegree+a:=by unfold a;omega
 have lo:256<=a:=by omega
 have hi:2*a<=7680\/8704<=2*a:=by omega
 obtain ⟨u,v⟩:=f.axes rfl o n
 apply grid u v (flat S) 1 2 0 255 5 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have d:j.val=0\/j.val=1\/j.val=2:=by omega
  have b:j'.val=0\/j'.val=1\/j'.val=2:=by omega
  rcases d with d|d|d<;>rcases b with b|b|b <;>
   simp only[d,b] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
lemma uC82 (f:Frame S 256 8192 (linear η high6) (linear η low6) p)(r:8192<=S.U.natDegree)(q:S.U.natDegree<9216):Cut S ((8900+S.U.natDegree)/3):=by
 have t:=f.top;have m:S.e.natDegree+max S.e.natDegree p.natDegree<=70:=by omega
 by_cases dt:S.U.natDegree=256*S.e.natDegree+128
 .obtain ⟨u,v⟩:=f.axes rfl dt m
  apply grid u v (flat S) 7 63 0 127 106 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>omega
  .omega
  .decide
 by_cases l:S.U.natDegree=256*S.e.natDegree+8192
 .have h:S.e.natDegree+max S.e.natDegree p.natDegree<=38:=by omega
  obtain ⟨u,v⟩:=f.axes rfl l h;obtain ⟨V,lV,uV,w⟩:=uBOU η f rfl h (by omega) l
  by_cases s:V<=255
  .apply grid u v w 1 0 2 63 2 _ (by decide) (by rw[f.len];decide)
    (sep52 (by omega) (by omega) (by omega)) (by omega) (by decide)
  apply grid u (flat S) w 1 0 1 255 3 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have g:k.val=0\/k.val=1:=by omega
   have c:k'.val=0\/k'.val=1:=by omega
   rcases g with g|g<;>rcases c with c|c <;>
    simp only[g,c] at eq<;>ext<;>dsimp only<;>omega
  .omega
  .decide
 let a:=S.U.natDegree-256*S.e.natDegree;have n:S.U.natDegree=256*S.e.natDegree+a:=by unfold a;omega
 have ha:256<=a:=by omega
 have o:a<=7936\/8448<=a:=by omega
 obtain ⟨u,v⟩:=f.axes rfl n m
 apply grid u v (flat S) 1 1 0 210 3 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;have d:j.val=0\/j.val=1:=by omega
  have b:j'.val=0\/j'.val=1:=by omega
  rcases d with d|d<;>rcases b with b|b <;>
   simp only[d,b] at eq<;>ext<;>dsimp only<;>omega
 .omega
 .decide
local notation "Lo" => (linear η low7)
local notation "Hi" => (linear η high7)
private def w7:List BF64:=[elt 0x340998b1cd2f49b4,elt 0x691a97499f4f8326,elt 0xb2a7395cf23ed6a1]
private lemma wH7:readVec η 6 w7 Hi=1:=by rw[ui0,show dot 6 w7 high7=1 by decide +kernel,map_one]
private lemma wL7_0:readVec η 6 w7 (Lo^(2^0))=0:=by rw[ujc,ui0,show dot 6 w7 (shift 0 low7)=0 by decide +kernel,map_zero]
private lemma wL7_1:readVec η 6 w7 (Lo^(2^1))=0:=by rw[ujc,ui0,show dot 6 w7 (shift 1 low7)=0 by decide +kernel,map_zero]
private lemma uDeK (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}(g:S.e.natDegree=d)(b:d+max d p.natDegree<= c)(h:p.natDegree<64)(dt:S.U.natDegree=512*S.e.natDegree+2048):
  ∃ V:ℕ,64<= V/\(V<=1536\/2560<= V/\V<=3584)/\Axis S 1 (2*512) c (d+2*(512*d)) V:=by
 have n:(Hi).natDegree<=4096:=ujC η high7 12 (by decide)
 have o:=f.start (ueW η high7) n (wH7 η) 2
 have k:=f.reduce (ueW η low7) dt 1 (by decide)
  (wL7_1 η) 3584 o (by decide) (by decide) (by
   intro m lo hi;exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
 by_cases i:Offset S 512 2 Hi η w7 2048
 .have j:=f.reduce (ueW η low7) dt 0 (by decide)
    (wL7_0 η) 1536 i (by decide) (by decide) (by
     intro m lo hi;exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish g b h (by decide) j
  exact ⟨V,l,Or.inl u,a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish g b h (by decide) k
 refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! hV
 exact i (off.skip 2048 hV (by
  intro m lo hi;exact ⟨by omega,power_gap 11 m lo (by omega)⟩))
lemma uBOV (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}(h:S.e.natDegree=d)(g:d+max d p.natDegree<= c)(j:p.natDegree<64)(dt:S.U.natDegree=512*S.e.natDegree+4096):
  ∃ V:ℕ,64<= V/\V<=3584/\Axis S 1 (1*512) c (d+1*(512*d)) V:=by
 have i:(Hi).natDegree<=4096:=ujC η high7 12 (by decide)
 have k:=f.start (ueW η high7) i (wH7 η) 1
 have b:=f.reduce (ueW η low7) dt 0 (by decide)
  (wL7_0 η) 3584 k (by decide) (by decide) (by
   intro m lo hi;exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish h g j (by decide) b
 exact ⟨V,l,by omega,a⟩
private lemma uDd8 (f:Frame S 512 4096 Hi Lo p)(dt:S.U.natDegree=512*S.e.natDegree+1024):
  uxX S 512 4 Hi η vec7 2048:=by
 have d:(Hi).natDegree<=4096:=ujC η high7 12 (by decide)
 have a:Pattern 2048 (denom S 4) (denom S 4*Hi) Hi:=by
  rw[denom,f.len,<-pow_mul];exact uAjl S.e Hi 11 (ueW η high7)
 have b:Pattern 2048 (denom S 4) (jet S 4 (2^2)) (Lo^(2^2)):=by
  have e:jet S 4 (2^2)=denom S 4*Lo^(2^2)+p^(2^11):=by
   rw[jet,show 4-2^2=0 by decide,pow_zero,one_mul,f.eu,add_pow_char_pow _ _ 2,
    mul_pow,denom,<-pow_mul p,f.len,mul_comm (Lo^(2^2))]
   rfl
  rw[e]
  have c:Pattern 2048 (denom S 4) (p^(2^11)) 0:=by
   refine ⟨fun i _ ne=> False.elim (ne (coeff_zero _)),?_⟩
   intro i ni;rw[coeff_zero,mul_zero];apply pure_coeff;rw[denom_deg,f.len];omega
  have al:Pattern 2048 (denom S 4) (denom S 4*Lo^(2^2)) (Lo^(2^2)):=by
   rw[denom,f.len,<-pow_mul];exact uAjl S.e _ 11 ((ueW η low7).twist 2)
  simpa only[add_zero] using al.add c
 obtain ⟨z,u⟩:=a.cancel b 2048 4096
  (natDegree_mul_le.trans (Nat.add_le_add_left d _)) (f.jet_deg dt (by decide))
  (by decide) (by intro m lo hi;exact ⟨by omega,power_gap 11 m lo hi⟩)
 refine ⟨C z*jet S 4 (2^2),Hi+C z*(Lo^(2^2)),(f.jet_pack (by decide)).scale z,
  (f.pattern (ueW η high7) 4).add ((f.jet_pattern (ueW η low7) 2 4 (by decide)).scale z),?_,u⟩
 rw[read_add,hi7,read_scale,lo7_2,mul_zero,add_zero]
private lemma uDeJ (f:Frame S 512 4096 Hi Lo p)(b:S.e.natDegree=0)(dt:S.U.natDegree=512*S.e.natDegree+1024):
  ∃ V:ℕ,32<=V/\(V<=512\/V=1536)/\Axis S 1 (4*512) 2 (0+4*(512*0)) V:=by
 have t:=f.top;have a:0+max 0 p.natDegree<=2:=by omega
 have c:p.natDegree<32:=by omega
 have i:=uDd8 η f dt
 have h:=f.uAWj (ueW η low7) dt 1 (by decide)
  (lo7_1 η) 1536 i (by decide) (by decide) (by
   intro m lo hi;exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 by_cases d:uxX S 512 4 Hi η vec7 1024
 .have g:=f.uAWj (ueW η low7) dt 0 (by decide)
    (lo7_0 η) 512 d (by decide) (by decide) (by
     intro m lo hi;exact ⟨by omega,power_gap 9 m lo hi⟩)
  obtain ⟨V,l,u,_,ax⟩:=f.uATQ b a c (by decide) g
  exact ⟨V,l,Or.inl u,ax⟩
 obtain ⟨V,l,u,off,ax⟩:=f.uATQ b a c (by decide) h
 refine ⟨V,l,Or.inr ?_,ax⟩
 by_contra! ht
 exact d (off.skip 1024 (show V<1536 by omega) (by
  intro m lo hi;exact ⟨by omega,power_gap 10 m lo (by omega)⟩))
lemma unp (f:Frame S 512 4096 Hi Lo p)(M:ℕ)(aa:S.U.natDegree<=4352/\S.U.natDegree+680<=2*M+1 \/
    4608<=S.U.natDegree/\S.U.natDegree<5376/\S.U.natDegree+520<=2*M+1):Cut S M:=by
 have t:=f.top
 by_cases y:S.U.natDegree=512*S.e.natDegree+256
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=18:=by lia
  obtain ⟨u,v⟩:=f.axes rfl y a
  apply grid u v (flat S) 2 15 0 255 42 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases z:S.U.natDegree=512*S.e.natDegree+512
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=19:=by lia
  obtain ⟨u,v⟩:=f.axes rfl z a
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases d:S.U.natDegree=512*S.e.natDegree+1024
 .by_cases l:S.e.natDegree=0
  .have a:0+max 0 p.natDegree<=2:=by lia
   obtain ⟨u,v⟩:=f.axes l (show S.U.natDegree=512*0+1024 by lia) a
   obtain ⟨V,lV,uV,w⟩:=uDeJ η f l d
   apply grid u v w 2 3 1 31 20 _ (by decide)
    (by rw[f.len];decide)
   .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq;have c:k.val=0\/k.val=1:=by lia
    have b:k'.val=0\/k'.val=1:=by lia
    rcases c with c|c<;>rcases b with b|b <;>
     simp only[c,b] at eq<;>ext<;>dsimp only<;>lia
   .lia
   .decide
  by_cases ab:S.e.natDegree=1
  .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=4:=by lia
   obtain ⟨u,v⟩:=f.axes rfl d a
   apply grid u v (flat S) 7 3 0 1023 31 _ (by decide)
    (by rw[f.len];decide)
   .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq;ext<;>dsimp only<;>lia
   .lia
   .decide
  have a:S.e.natDegree+max S.e.natDegree p.natDegree<=18:=by lia
  obtain ⟨u,v⟩:=f.axes rfl d a
  apply grid u v (flat S) 3 3 0 1023 15 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases m:S.U.natDegree=512*S.e.natDegree+1536
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=17:=by lia
  obtain ⟨u,v⟩:=f.axes rfl m a
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases g:S.U.natDegree=512*S.e.natDegree+2048
 .by_cases big:4<=S.e.natDegree
  .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=16:=by lia
   obtain ⟨u,v⟩:=f.axes rfl g a
   apply grid u v (flat S) 7 1 0 2047 15 _ (by decide)
    (by rw[f.len];decide)
   .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq;ext<;>dsimp only<;>lia
   .lia
   .decide
  have a:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by lia
  obtain ⟨u,v⟩:=f.axes rfl g a;obtain ⟨V,lV,uV,w⟩:=uDeK η f rfl a (by lia) g
  by_cases sm:V<=511
  .apply grid u v w 1 1 3 63 9 _ (by decide) (by rw[f.len];decide)
    (sep52 (by lia) (by lia) (by lia)) (by lia) (by decide)
  apply grid u v w 2 1 1 511 11 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have c:k.val=0\/k.val=1:=by lia
   have b:k'.val=0\/k'.val=1:=by lia
   rcases c with c|c<;>rcases b with b|b <;>
    simp only[c,b] at eq<;>ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases n:S.U.natDegree=512*S.e.natDegree+2560
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=15:=by lia
  obtain ⟨u,v⟩:=f.axes rfl n a
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases o:S.U.natDegree=512*S.e.natDegree+3072
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=14:=by lia
  obtain ⟨u,v⟩:=f.axes rfl o a
  apply grid u v (flat S) 2 3 0 1023 11 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases q:S.U.natDegree=512*S.e.natDegree+3584
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=13:=by lia
  obtain ⟨u,v⟩:=f.axes rfl q a
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases h:S.U.natDegree=512*S.e.natDegree+4096
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=12:=by lia
  obtain ⟨u,v⟩:=f.axes rfl h a;obtain ⟨V,lV,uV,w⟩:=uBOV η f rfl a (by lia) h
  by_cases sm:V<=511
  .apply grid u v w 1 0 4 63 5 _ (by decide) (by rw[f.len];decide)
    (sep52 (by lia) (by lia) (by lia)) (by lia) (by decide)
  apply grid u v w 3 0 1 511 7 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;have c:k.val=0\/k.val=1:=by lia
   have b:k'.val=0\/k'.val=1:=by lia
   rcases c with c|c<;>rcases b with b|b <;>
    simp only[c,b] at eq<;>ext<;>dsimp only<;>lia
  .lia
  .decide
 by_cases r:S.U.natDegree=512*S.e.natDegree+4608
 .have a:S.e.natDegree+max S.e.natDegree p.natDegree<=11:=by lia
  obtain ⟨u,v⟩:=f.axes rfl r a
  apply grid u v (flat S) 1 7 0 511 15 _ (by decide)
   (by rw[f.len];decide)
  .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq;ext<;>dsimp only<;>lia
  .lia
  .decide
 have s:S.U.natDegree=512*S.e.natDegree+5120:=by lia
 have a:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by lia
 obtain ⟨u,v⟩:=f.axes rfl s a
 apply grid u v (flat S) 2 3 0 1023 11 _ (by decide)
  (by rw[f.len];decide)
 .rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq;ext<;>dsimp only<;>lia
 .lia
 .decide
end
end
end
section
set_option maxRecDepth 5300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]}
def ut6 (S:Source F)(P r:ℕ)(h:F[X])(η:BF64 →+* F)(w:List BF64)(v:ℕ):Prop:=
 ∃ q g:F[X],Packed S 0 (r*S.ℓ) 0 q /\
  Pattern P (denom S r) (denom S r*h+q) g/\readVec η 4 w g=1 /\
  (denom S r*h+q).natDegree<=(denom S r).natDegree+v
variable {η:BF64 →+* F} {w:List BF64}
lemma Frame.uDeB (f:Frame S P D h l p)(sh:Sparse h)(a:h.natDegree<=D)(id:readVec η 4 w h=1)(r:ℕ):ut6 S P r h η w D:=by
 have z:Packed S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.denom_pack r).scale 0
 refine ⟨0,h,z,by simpa using f.pattern sh r,id,?_⟩
 rw[add_zero];exact natDegree_mul_le.trans (Nat.add_le_add_left a _)
lemma Frame.uAk7 (f:Frame S P D h l p)(c:Sparse l) {T v:ℕ}(dt:S.U.natDegree=P*S.e.natDegree+T)(i:ℕ)(b:2^i<= r)(k:readVec η 4 w (l^(2^i))=0)(u:ℕ)(o:ut6 S P r h η w v)(t:v=2^i*T)(s:0< v)(n: ∀ m:ℕ,u < m→m<v -> ¬P∣m/\¬∃ j,m=2^j):
  ut6 S P r h η w u:=by obtain ⟨q,g,z,pt,rd,d⟩:=o;obtain ⟨a,da⟩:=pt.cancel (f.jet_pattern c i r b) u v d (by rw[t,f.jet_deg dt b]) s n;let Q:=jet S r (2^i);refine ⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.jet_pack b).scale a),?_,?_,?_⟩;{rw[<-add_assoc];exact pt.add ((f.jet_pattern c i r b).scale a)};{rw[read_add,rd,read_scale,k,mul_zero,add_zero]};rw[<-add_assoc];exact da
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {P D r:ℕ} {h l p:F[X]} {η:BF64 →+* F} {w:List BF64}
lemma Frame.axis53 (f:Frame S P D h l p) {d c T:ℕ} {q:F[X]}(g:S.e.natDegree=d)(w:d+max d p.natDegree<= c)(x:p.natDegree<16)(v:16<= T)(z:Packed S 0 (r*S.ℓ) 0 q)(j:(denom S r*h+q).natDegree=(denom S r).natDegree+T):
  Axis S 1 (r*P) c (d+r*(P*d)) T:=by
 let E:=denom S r;let H:=E*h+q;have en:E≠0:=denom_ne S r f.en;have de:E.natDegree=r*(P*d):=by unfold E;rw[denom_deg,f.len,g]
 change H.natDegree=E.natDegree+T at j;have m:E.natDegree+16<= H.natDegree:=by omega
 have n:H≠0:=by intro z;rw[z,natDegree_zero] at m;omega
 obtain ⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa[g])
 have base:Packed S 1 (r*P) c (S.e*E):=by
  simpa only[add_zero,zero_add,f.len] using b.mul (f.denom_pack r)
 have k:Packed S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only[add_zero,zero_add,f.len] using (a.mul (f.denom_pack r)).add (b.mul z)
 have top:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have id:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have i:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en n,j,g,de,add_assoc]
  have s:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[i,de];omega)
  rw[id,natDegree_add_eq_left_of_natDegree_lt s,i]
 have t:S.J*E+S.e*q≠0:=by intro o;rw[o,natDegree_zero] at top;omega
 exact ⟨⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,g,de],base⟩,⟨_,t,top,k⟩⟩
lemma Frame.uATR (f:Frame S P D h l p) {d c v:ℕ}(b:S.e.natDegree=d)(t:d+max d p.natDegree<= c)(y:p.natDegree<16)(len:2^(4+w.length)<= P)(n:ut6 S P r h η w v):
  ∃ T:ℕ,16<= T/\T<= v/\ut6 S P r h η w T/\Axis S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=n;let E:=denom S r;let H:=E*h+q;have en:E≠0:=denom_ne S r f.en;have de:E.natDegree=r*(P*d):=by unfold E;rw[denom_deg,f.len,b]
 have aa:E.natDegree+16<= H.natDegree:=by
  by_contra! sm
  have j:readVec η 4 w g=readVec η 4 w 0:=by
   apply read_agree;intro i lo hi;have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi).trans_le len
   have x: ¬P∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have ll:16<=(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
   have top:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have s:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ x).symm.trans top;rw[coeff_zero];exact (mul_eq_zero.mp s).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,read_zero] at j;exact one_ne_zero j
 let T:=H.natDegree-E.natDegree;have k:H.natDegree=E.natDegree+T:=by unfold T;omega
 have a:16<= T:=by omega
 have o:T<= v:=by change H.natDegree<= E.natDegree+v at dg;omega
 exact ⟨T,a,o,⟨q,g,z,pt,rd,k.le⟩,f.axis53 b t y a z k⟩
lemma ut6.skip {u v:ℕ}(a:ut6 S P r h η w u)(k:ℕ)(c:u<v)(b: ∀ i:ℕ,k < i→i<v -> ¬P∣i/\¬∃ j,i=2^j):
  ut6 S P r h η w k:=by obtain ⟨q,g,z,pt,rd,dg⟩:=a;exact ⟨q,g,z,pt,rd,pt.skip k v (by omega) b⟩
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low6)
local notation "Hi" => (linear η high6)
private def vec53:List BF64:=[elt 0x95c3b83658ce1795,elt 0xd4ccdb1b937ae16f,
 elt 0x3f4517e98a78fe80,elt 0xbdee1d452d737a09]
private lemma hi53:readVec η 4 vec53 Hi=1:=by rw[ui0,show dot 4 vec53 high6=1 by decide +kernel,map_one]
private lemma lo53_0:readVec η 4 vec53 (Lo^(2^0))=0:=by rw[ujc,ui0,show dot 4 vec53 (shift 0 low6)=0 by decide +kernel,map_zero]
private lemma lo53_1:readVec η 4 vec53 (Lo^(2^1))=0:=by rw[ujc,ui0,show dot 4 vec53 (shift 1 low6)=0 by decide +kernel,map_zero]
private lemma lo53_2:readVec η 4 vec53 (Lo^(2^2))=0:=by rw[ujc,ui0,show dot 4 vec53 (shift 2 low6)=0 by decide +kernel,map_zero]
private lemma uDdJ (f:Frame S 256 8192 Hi Lo p)(dt:S.U.natDegree=256*S.e.natDegree+2048):
  ∃ w:F[X],jet S 4 3=(S.e*p^3)^256+w /\
   w.natDegree=(denom S 4).natDegree+4224:=by
 let a:=S.e^S.ℓ;let b:=p^S.ℓ;let c:=a*b*(Lo*a)^2;refine ⟨jet S 4 2*Lo+c,?_,?_⟩
 .have uc:S.U^2=(Lo*a)^2+b^2:=by rw[f.eu,add_pow_char _ _ 2]
  have i:(S.e*p^3)^256=a*b^3:=by
   unfold a b;rw[f.len,mul_pow,<-pow_mul,<-pow_mul,show 3*256=256*3 by decide]
  rw[i,jet,jet,show 4-3=1 by decide,pow_one,show 4-2=2 by decide,
   pow_succ S.U 2,uc,f.eu]
  change a*((((Lo*a)^2+b^2)*(Lo*a+b)))=a*b^3+(a^2*((Lo*a)^2+b^2)*Lo+c);unfold c;ring
 have ld:(Lo).natDegree=128:=udv η low6 7 ujt.1 ujt.2;have k:Lo≠0:=by intro e;rw[e,natDegree_zero] at ld;omega
 have g:(jet S 4 2).natDegree=(denom S 4).natDegree+4096:=
  f.jet_deg dt (by decide)
 have j:jet S 4 2≠0:=by intro e;rw[e,natDegree_zero] at g;omega
 have d:(jet S 4 2*Lo).natDegree=(denom S 4).natDegree+4224:=by
  rw[natDegree_mul j k,ld,g]
 have h:c.natDegree<(denom S 4).natDegree+4224:=by
  have t:=f.top;have m:a.natDegree=256*S.e.natDegree:=by unfold a;rw[natDegree_pow,f.len]
  have db:b.natDegree=256*p.natDegree:=by unfold b;rw[natDegree_pow,f.len]
  have l:(a*b).natDegree<=a.natDegree+b.natDegree:=natDegree_mul_le;have n:(Lo*a).natDegree<=128+a.natDegree:=natDegree_mul_le.trans (by rw[ld])
  unfold c;apply natDegree_mul_le.trans_lt;rw[natDegree_pow,denom_deg,f.len];omega
 rw[natDegree_add_eq_left_of_natDegree_lt (h.trans_eq d.symm),d]
private lemma uCXf (f:Frame S 256 8192 Hi Lo p)(dt:S.U.natDegree=256*S.e.natDegree+2048)(d:S.e.natDegree<=1)(l:ut6 S 256 4 Hi η vec53 6144)(no:¬ut6 S 256 4 Hi η vec53 5888):
  ∃ V:ℕ,4224<=V/\V<=5888/\Axis S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=l;let E:=denom S 4;let P:=(S.e*p^3)^256;let H:=E*Hi+q;have t:=f.top;have j:p.natDegree=S.e.natDegree+8:=by omega
 have r:p≠0:=by intro e;rw[e,natDegree_zero] at j;omega
 have m:P.natDegree=E.natDegree+6144:=by
  unfold P E;rw[natDegree_pow,natDegree_mul f.en (pow_ne_zero _ r),natDegree_pow,j,denom_deg,f.len];omega
 have c:Pattern 256 E P 0:=by
  refine ⟨fun i _ h=>False.elim (h (coeff_zero _)),?_⟩
  intro i ni;rw[coeff_zero,mul_zero];apply pure_coeff (S.e*p^3) 8;unfold E;rw[denom_deg,f.len];omega
 obtain ⟨a,ad⟩:=pt.cancel c 5888 6144 dg m (by decide)
  (by intro i lo hi;exact ⟨by omega,power_gap 12 i (by omega) (by omega)⟩)
 have an:a≠0:=by
  intro ha;apply no;refine ⟨q,g,z,pt,rd,?_⟩;simpa only[ha,map_zero,zero_mul,add_zero] using ad
 obtain ⟨w,eq,wd⟩:=uDdJ η f dt;let W:=H+C a*P;let Q:=q+C a*jet S 4 3;let A:=E*Hi+Q
 have id:A=W+C a*w:=by
  unfold A Q W H P;rw[eq,mul_add]
  abel
 have b:(C a*w).natDegree=E.natDegree+4224:=by rw[natDegree_C_mul an,wd]
 have ne:W.natDegree≠E.natDegree+4224:=by
  intro o
  exact power_gap 12 4224 (by decide) (by decide)
   ((pt.add (c.scale a)).degree 4224 o (by decide) (by decide))
 have v:E.natDegree+4224<=A.natDegree:=by
  rw[id];rcases lt_or_gt_of_ne ne with sm|lg
  .rw[natDegree_add_eq_right_of_natDegree_lt (sm.trans_eq b.symm),b]
  rw[natDegree_add_eq_left_of_natDegree_lt (b.trans_lt lg)];exact lg.le
 have s:A.natDegree<=E.natDegree+5888:=by
  rw[id];exact (natDegree_add_le _ _).trans (max_le ad (by rw[b];omega))
 have k:Packed S 0 (4*S.ℓ) 0 Q:=z.add ((f.jet_pack (by decide)).scale a)
 let V:=A.natDegree-E.natDegree;have n:A.natDegree=E.natDegree+V:=by unfold V;omega
 exact ⟨V,by omega,by omega,f.axis53 rfl (by omega) (by omega) (by omega) k n⟩
private lemma step53 (f:Frame S 256 8192 Hi Lo p)(dt:S.U.natDegree=256*S.e.natDegree+2048)(d:S.e.natDegree<=1):
  ∃ V:ℕ,16<=V/\(V<=1792\/2304<=V/\V<=3840\/4224<=V/\V<=5888\/6400<=V/\V<=7936)/\
   Axis S 1 (4*256) 10 (S.e.natDegree+4*(256*S.e.natDegree)) V:=by
 have t:=f.top;have b:S.e.natDegree+max S.e.natDegree p.natDegree<=10:=by lia
 have c:p.natDegree<16:=by lia
 have o:(Hi).natDegree<=8192:=ujC η high6 13 (by decide)
 have st:=f.uDeB (ueW η high6) o (hi53 η) 4
 have n:=f.uAk7 (ueW η low6) dt 2 (by decide)
  (lo53_2 η) 7936 st (by decide) (by decide) (by
   intro m lo hi;exact ⟨by lia,power_gap 12 m (by omega) hi⟩)
 by_cases h:ut6 S 256 4 Hi η vec53 4096
 .have k:=f.uAk7 (ueW η low6) dt 1 (by decide)
   (lo53_1 η) 3840 h (by decide) (by decide) (by
    intro m lo hi;exact ⟨by lia,power_gap 11 m (by omega) hi⟩)
  by_cases i:ut6 S 256 4 Hi η vec53 2048
  .have j:=f.uAk7 (ueW η low6) dt 0 (by decide)
    (lo53_0 η) 1792 i (by decide) (by decide) (by
     intro m lo hi;exact ⟨by lia,power_gap 10 m (by omega) hi⟩)
   obtain ⟨V,l,u,_,a⟩:=f.uATR rfl b c (by decide) j
   exact ⟨V,l,Or.inl u,a⟩
  obtain ⟨V,l,u,off,a⟩:=f.uATR rfl b c (by decide) k
  refine ⟨V,l,.inr (.inl ⟨?_,u⟩),a⟩
  by_contra! hV
  exact i (off.skip 2048 hV (by
   intro m lo hi;exact ⟨by lia,power_gap 11 m lo (by omega)⟩))
 by_cases upper:ut6 S 256 4 Hi η vec53 5888
 .obtain ⟨V,l,u,off,a⟩:=f.uATR rfl b c (by decide) upper
  refine ⟨V,l,.inr (.inr (.inl ⟨?_,u⟩)),a⟩
  by_contra! hV
  exact h (off.skip 4096 hV (by
   intro m lo hi;exact ⟨by lia,power_gap 12 m lo (by omega)⟩))
 by_cases g:ut6 S 256 4 Hi η vec53 6144
 .obtain ⟨V,l,u,a⟩:=uCXf η f dt d g upper
  exact ⟨V,by lia,.inr (.inr (.inl ⟨l,u⟩)),a⟩
 obtain ⟨V,l,u,off,a⟩:=f.uATR rfl b c (by decide) n
 refine ⟨V,l,.inr (.inr (.inr ⟨?_,u⟩)),a⟩
 by_contra! hV
 exact g (off.skip 6144 hV (by
  intro m lo hi;exact ⟨by lia,power_gap 12 m (by omega) (by omega)⟩))
end
end
end
