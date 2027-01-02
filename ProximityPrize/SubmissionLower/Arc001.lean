import ProximityPrize.SubmissionLower.Bentcrop6_14
import ProximityPrize.SubmissionLower.Arc064
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000
set_option autoImplicit false
section
-- ArcHeight
section
set_option autoImplicit false
/- AsterShift71 -/
section
/-! Fixing the basis and its true locator multipliers in a scalar family. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol
open scoped Classical
theorem a5O{E J:Type} [Field E](x:J→E)(s:Finset J)
  (hx:Function.Injective x){i:J}(hi:i∈s):
  ¬ (Polynomial.X-C (x i))*(Polynomial.X-C (x i))∣akH x s:=by
 intro hd
 have dec:akH x s=(Polynomial.X-C (x i))*akH x (s.erase i):=
  (Finset.mul_prod_erase _ (fun j=>Polynomial.X-C (x j)) hi).symm
 rw[dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 exact notMem_erase i s ((akJ x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))
namespace Family
variable(f:Family){z y:K}
theorem fits(hdeg:∀{z},z∈f.aaR→(f.g z).natDegree≤131961)(hz:z∈f.aaR):
  Fit 132080 215948 (f.g z*f.akO z) (f.akO z):=by
 have h:=f.a5P hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=hdeg hz
 omega
theorem akl(z:K):
  Matches P1.node f.r univ (f.g z*f.akO z) (f.akO z):=
 fun i _=>f.interpolate z i
theorem independent(hz:z∈f.aaR)(hy:y∈f.aaR)(hne:z≠y):
  f.g z*f.akO z*f.akO y-f.akO z*(f.g y*f.akO y)≠0:=by
 rw[show f.g z*f.akO z*f.akO y-f.akO z*(f.g y*f.akO y) =
  (f.g z-f.g y)*f.akO z*f.akO y by ring]
 exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.a5R z))
  (f.a5R y)
structure Basis extends Duo P1.node f.r univ 132080 where
 d:ℕ
 akD:a+d=197112
 ali:b=197112+d
 range:d≤18836
 aj9:∀{z},z∈f.aaR→(f.g z).natDegree≤131961
theorem basis(hdeg:∀{z},z∈f.aaR→(f.g z).natDegree≤131961):Nonempty f.Basis:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ 132080
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.akl z) (f.fits hdeg hz)
  (f.akl y) (f.fits hdeg hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-197112,by omega,by omega,by omega,hdeg⟩⟩
theorem a5T{i:I}(hi:i∈f.akR z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i))∣f.akO z:=by
 exact a5O P1.node _ P1.node.injective hi
theorem a5V{i:I}(hi:i∈f.akR z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
   f.g z*f.akO z-C (f.r i)*f.akO z:=by
 intro hd
 rw[←sub_mul] at hd
 have hpr:=prime_X_sub_C (P1.node i)
 have hn:¬ Polynomial.X-C (P1.node i)∣f.g z-C (f.r i):=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_C,sub_eq_zero]
  exact f.ayh.mp hi
 obtain⟨T,hT⟩:=dvd_iff_isRoot.mpr ((f.a5Q z i).mpr hi)
 rw[hT,mul_left_comm,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 have hc:=(hpr.dvd_or_dvd hd).resolve_left hn
 apply f.a5T hi
 rw[hT]
 exact mul_dvd_mul_left _ hc
end Family
namespace Family.Basis
variable{f:Family}(b:f.Basis){z:K}
structure ajU(z:K) where
 L:Polynomial K
 M:Polynomial K
 a5W:Small b.a 215948 L
 a5X:Small b.b 215948 M
 abE:f.g z*f.akO z=L*b.P+M*b.R
 denominator:f.akO z=L*b.Q+M*b.S
theorem akh(hz:z∈f.aaR):Nonempty (b.ajU z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.akl z) (f.fits b.aj9 hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace ajU
variable{b}(h:b.ajU z)
theorem ne:h.L≠0∨h.M≠0:=by
 by_contra! hn
 exact f.a5R z (by rw[h.denominator,hn.1,hn.2,zero_mul,zero_add,zero_mul])
theorem aj1{i:I}(hi:i∈f.akR z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.a5V hi
 rw[h.abE,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end ajU
end Family.Basis
end aaa
end
end
/- AsterSplit71 -/
section
/-! The true power-series defect factors into a common hit locator and a
short multiplier. At a miss the complementary linear combination is
proportional to the denominator row of the interpolation basis. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E:Type} [Field E]{f:Family}{z:K}{b:f.Basis}
def translate(ρ:K →+* E)(u:E)(P:Polynomial K):=
 taylor u (P.map ρ)
variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)
theorem al2:(translate ρ u P).natDegree=P.natDegree:=by
 rw[translate,natDegree_taylor,natDegree_map]
theorem al4:translate ρ u (P*Q)=translate ρ u P*translate ρ u Q:=by
 rw[translate,Polynomial.map_mul,taylor_mul]
 rfl
theorem anF:translate ρ u (P-Q)=translate ρ u P-translate ρ u Q:=by
 rw[translate,Polynomial.map_sub,map_sub]
 rfl
theorem a5Y:translate ρ u (-P)= -translate ρ u P:=by
 rw[translate,Polynomial.map_neg,map_neg]
 rfl
theorem al3(v:K):
  eval (ρ v-u) (translate ρ u P)=ρ (eval v P):=by
 rw[translate,taylor_apply,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,
  eval_map_apply]
namespace Family
def aks(f:Family)(z:K):=akH P1.node (f.akt z)
theorem cover(f:Family)(z:K):
  f.akO z*f.aks z=akH P1.node univ:=by
 unfold akO aks akH akR
 rw[mul_comm]
 exact prod_mul_prod_compl _ _
namespace Basis.ajU
variable(l:b.ajU z)
theorem alA:b.P-f.g z*b.Q=f.aks z*l.M:=by
 apply mul_left_cancel₀ (f.a5R z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.abE
theorem alB:b.R-f.g z*b.S=f.aks z*(-l.L):=by
 apply mul_left_cancel₀ (f.a5R z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.abE
theorem akr:l.M.natDegree+b.d≤18836:=by
 have:=b.ali
 rcases l.a5X with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem akq:l.L.natDegree≤18836+b.d:=by
 have:=b.akD
 rcases l.a5W with h|h
 · rw[h,natDegree_zero]
   omega
 omega
theorem akQ{i:I}(hi:i∈f.akR z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.a5Q z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.aj1 hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end Basis.ajU
end Family
end aaa
end
end
/- AsterFrame71 -/
section
/-! Transport of order bases under coefficient embeddings and translation.
The zero set of a denominator may be removed without losing the interpolation
identity at any retained site. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F J:Type} [Field E][Field F]{x w:J→E}{s:Finset J}
 {D a b n:ℕ}{P Q R S:Polynomial E}
def ak0(ρ:K →+* E)(u:E)(i:I):=ρ (P1.node i)-u
theorem ak1(ρ:K →+* E)(u:E):Function.Injective (ak0 ρ u):=
 fun _ _ h=>P1.node.injective (ρ.injective (sub_left_inj.mp h))
def move(ρ:K →+* E)(u:E):Polynomial K →+* Polynomial E:=
 (taylorAlgHom u).toRingHom.comp (Polynomial.mapRingHom ρ)
theorem a5S(ρ:K →+* E)(u:E)(a:K):
  move ρ u (Polynomial.X-C a)=Polynomial.X-C (ρ a-u):=by
 have hm:∀P,move ρ u P=translate ρ u P:=fun _=>rfl
 rw[hm,translate,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
  taylor_X,taylor_C,map_sub]
 ring
namespace Duo
def a5U(d:Duo x w s D)(T:Polynomial E →+* Polynomial F)
  (ρ:E →+* F)(y:J→F)
  (hdeg:∀U,(T U).natDegree=U.natDegree)
  (hline:∀i,T (Polynomial.X-C (x i))=Polynomial.X-C (y i))
  (heval:∀i U,eval (y i) (T U)=ρ (eval (x i) U)):
  Duo y (ρ ∘ w) s D where
 P:=T d.P
 Q:=T d.Q
 R:=T d.R
 S:=T d.S
 a:=d.a
 b:=d.b
 akj:=by
  refine⟨by rw[hdeg];exact d.akj.num,?_⟩
  rw[hdeg]
  exact d.akj.den.imp_left fun h=>by rw[h,map_zero]
 akk:=by
  refine⟨by rw[hdeg];exact d.akk.num,?_⟩
  rw[hdeg]
  exact d.akk.den.imp_left fun h=>by rw[h,map_zero]
 sum:=d.sum
 det:=by
  rw[←map_mul,←map_mul,←map_sub,d.det,akH,akH,map_prod]
  exact prod_congr rfl fun i _=>hline i
 left:=fun i hi=>by rw[heval,heval,d.left i hi,map_mul,Function.comp_apply]
 right:=fun i hi=>by rw[heval,heval,d.right i hi,map_mul,Function.comp_apply]
def lift(d:Duo x w s D)(ρ:E →+* F):Duo (ρ ∘ x) (ρ ∘ w) s D:=
 d.a5U (Polynomial.mapRingHom ρ) ρ (ρ ∘ x) (fun _=>natDegree_map ρ)
  (fun i=>by
   change (Polynomial.X-C (x i)).map ρ=_
   rw[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply])
  (fun i _=>eval_map_apply ρ (x i))
def shift{w:I→K}{s:Finset I}(d:Duo P1.node w s D)
  (ρ:K →+* E)(u:E):Duo (ak0 ρ u) (ρ ∘ w) s D:=
 d.a5U (move ρ u) ρ (ak0 ρ u) (al2 ρ u)
  (fun i=>a5S ρ u (P1.node i)) (fun i U=>al3 ρ u U (P1.node i))
end Duo
theorem Fit.combine(h:Fit D a P Q)(g:Fit D b R S)(A B:Polynomial E)
  (ha:a+A.natDegree≤n)(hb:b+B.natDegree≤n):
  Fit D n (P*A+R*B) (Q*A+S*B):=by
 simpa only[sub_neg_eq_add] using ((h.mul A).mono ha).sub ((g.mul B).mono hb).neg
theorem Matches.combine(h:Matches x w s P Q)(g:Matches x w s R S)
  (A B:Polynomial E):
  Matches x w s (P*A+R*B) (Q*A+S*B):=by
 intro i hi
 simp only[eval_add,eval_mul,h i hi,g i hi]
 ring
variable[Fintype J][DecidableEq J]
theorem a5M(hx:Function.Injective x)(h:Matches x w univ P Q)
  (hg:Fit D n P Q)(hq:Q≠0)(hs:∀i,i∈s↔eval (x i) Q≠0):
  ∃U V,P=akH x sᶜ*U∧Q=akH x sᶜ*V ∧
   Matches x w s U V∧Fit D (n-sᶜ.card) U V∧sᶜ.card≤n:=by
 obtain⟨V,hV⟩:=(a5N x sᶜ hx (P:=Q)).mpr (fun i hi=>
  not_not.mp (mt (hs i).mpr (mem_compl.mp hi)))
 obtain⟨U,hU⟩:=(a5N x sᶜ hx (P:=P)).mpr (fun i hi=>by
  rw[h i (mem_univ i),hV,eval_mul,(akJ x sᶜ hx i).mpr hi,zero_mul,mul_zero])
 have hne:V≠0:=fun hh=>hq (by rw[hV,hh,mul_zero])
 have hb:=hg.den.resolve_left hq
 rw[hV,natDegree_mul (aJv _ _) hne,akI] at hb
 refine⟨U,V,hU,hV,?_,⟨?_,.inr (by omega)⟩,by omega⟩
 · intro i hi
   have hn:eval (x i) (akH x sᶜ)≠0:=fun e=>
    (mem_compl.mp ((akJ x sᶜ hx i).mp e)) hi
   apply mul_left_cancel₀ hn
   rw[←eval_mul,←hU,h i (mem_univ i),hV,eval_mul,mul_left_comm]
 · by_cases hu:U=0
   · rw[hu,natDegree_zero];omega
   have h':=hg.num
   rw[hU,natDegree_mul (aJv _ _) hu,akI] at h'
   omega
end aaa
end
end
/- AsterResidual71 -/
section
/-! Reduction of the interpolation pair at sites whose denominators vanish
identically on the prime. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical
variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]{x w:J→E}
 {s:Finset J}{D n t k:ℕ}
namespace Duo
variable(d:Duo x w univ D)(g:Duo x w s D)(ρ:E →+* F)(A B:Polynomial F)
def akS:Polynomial F:=d.P.map ρ*A+d.R.map ρ*B
def akT:Polynomial F:=d.Q.map ρ*A+d.S.map ρ*B
def alf:Finset J:=univ.filter fun i=>eval (ρ (x i)) (d.akT ρ A B)≠0
theorem akN(i:J):i∈d.alf ρ A B↔
  eval (ρ (x i)) (d.akT ρ A B)≠0:=by simp only[alf,mem_filter,mem_univ,true_and]
structure Residual(d:Duo x w univ D) (g:Duo x w s D) (ρ:E →+* F)
  (A B:Polynomial F)(t:ℕ) where
 L:Polynomial F
 M:Polynomial F
 aka:L.natDegree≤t
 akb:M.natDegree≤t
 num:d.akS ρ A B=akH (ρ ∘ x) sᶜ*(L*g.P.map ρ+M*g.R.map ρ)
 den:d.akT ρ A B=akH (ρ ∘ x) sᶜ*(L*g.Q.map ρ+M*g.S.map ρ)
 agI:∀i∈s,eval (ρ (x i)) (d.akT ρ A B)≠0
theorem residual(hx:Function.Injective x)(hg:g.a≤g.b)
  (ha:d.a+A.natDegree≤n)(hb:d.b+B.natDegree≤n)
  (hq:d.akT ρ A B≠0)(hs:s=d.alf ρ A B):
  ∃t,t+g.a+sᶜ.card=n∧Nonempty (d.Residual g ρ A B t):=by
 have hin:=ρ.injective.comp hx
 have htm:Matches (ρ ∘ x) (ρ ∘ w) univ (d.akS ρ A B) (d.akT ρ A B):=
  (d.lift ρ).left.combine (d.lift ρ).right A B
 have htf:Fit D n (d.akS ρ A B) (d.akT ρ A B):=
  (d.lift ρ).akj.combine (d.lift ρ).akk A B ha hb
 have hmem:∀i,i∈s↔eval ((ρ ∘ x) i) (d.akT ρ A B)≠0:=
  fun i=>hs.symm ▸ d.akN ρ A B i
 obtain⟨U,V,hU,hV,hm,hf,hc⟩:=a5M hin htm htf hq hmem
 obtain⟨L,M,hL,hM,hu,hv⟩:=(g.lift ρ).solve hin hm hf
 change Small g.a (n-sᶜ.card) L at hL
 change Small g.b (n-sᶜ.card) M at hM
 have hne:L≠0∨M≠0:=by
  by_contra! hh
  apply hq
  rw[hV,hv,hh.1,hh.2,zero_mul,zero_mul,zero_add,mul_zero]
 have hc':g.a≤n-sᶜ.card:=hne.elim (fun h=>hL.le h) (fun h=>hg.trans (hM.le h))
 refine⟨n-sᶜ.card-g.a,by omega,⟨⟨L,M,?_,?_,?_,?_,fun i hi=>(hmem i).mp hi⟩⟩⟩
 · rcases hL with h|h
   · rw[h,natDegree_zero];omega
   omega
 · rcases hM with h|h
   · rw[h,natDegree_zero];omega
   omega
 · rw[hU,hu]
   rfl
 · rw[hV,hv]
   rfl
end Duo
end aaa
end
end
end
end
section
-- ArcTables
section
set_option autoImplicit false
/- AsterConsecutive71 -/
section
/-! Consecutive singular Taylor systems determine one coprime multiplier
pair. This lemma is purely univariate and does not use differential invariance. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial
open scoped Classical
variable{E:Type} [Field E]{a b d k m n y:ℕ}
variable{V W L M R S A B:Polynomial E}
def Approx(V W:Polynomial E)(d y:ℕ)(L M:Polynomial E):Prop:=
 (L≠0∨M≠0)∧L.natDegree<y+d∧M.natDegree+d<y ∧
  Polynomial.X^(2*y)∣V*L+W*M
theorem au3{f:Polynomial E}(hd:f.natDegree<n)
  (h:Polynomial.X^n∣f):f=0:=by
 by_contra hn
 have he:=Polynomial.natDegree_le_of_dvd h hn
 rw[natDegree_X_pow] at he
 exact hd.not_ge he
theorem auF{f g:Polynomial E}(hg:g≠0)
  (hd:g.natDegree+m≤n)(h:Polynomial.X^n∣g*f):
  Polynomial.X^m∣f:=by
 by_cases hf:f=0
 · rw[hf];exact dvd_zero _
 have h₁:n≤(g*f).rootMultiplicity 0:=
  (le_rootMultiplicity_iff (mul_ne_zero hg hf)).mpr (by simpa using h)
 rw[rootMultiplicity_mul (mul_ne_zero hg hf)] at h₁
 have h₂:g.rootMultiplicity 0≤g.natDegree:=by
  have hx:(Polynomial.X:Polynomial E)^(g.rootMultiplicity 0)∣g:=by
   simpa using ((le_rootMultiplicity_iff hg (a:=0)).mp le_rfl)
  simpa only[natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hx hg
 have h₃:m≤f.rootMultiplicity 0:=by omega
 simpa using (le_rootMultiplicity_iff hf).mp h₃
theorem bfv(hv:¬ Polynomial.X∣V)
  (hL:Polynomial.X^n∣V*L+W*M)(hR:Polynomial.X^n∣V*R+W*S)
  (hs:L.natDegree+S.natDegree<n)(hr:M.natDegree+R.natDegree<n):
  L*S=M*R:=by
 apply sub_eq_zero.mp
 apply au3 (lt_of_le_of_lt (natDegree_sub_le _ _)
  (max_lt (natDegree_mul_le.trans_lt hs) (natDegree_mul_le.trans_lt hr)))
 apply prime_X.pow_dvd_of_dvd_mul_left n hv
 rw[show V*(L*S-M*R)=(V*L+W*M)*S-(V*R+W*S)*M by ring]
 exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left hR _)
namespace Approx
theorem nonzero(h:Approx V W d y L M)
  (hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W):
  L≠0∧M≠0:=by
 obtain⟨hne,hl,hm,hf⟩:=h
 constructor
 · intro h
   have hM:=hne.resolve_left (not_not.mpr h)
   rw[h,mul_zero,zero_add] at hf
   exact hM (au3 (by omega:M.natDegree<2*y)
    (prime_X.pow_dvd_of_dvd_mul_left _ hw hf))
 · intro h
   have hL:=hne.resolve_right (not_not.mpr h)
   rw[h,mul_zero,add_zero] at hf
   exact hL (au3 (by omega:L.natDegree<2*y)
    (prime_X.pow_dvd_of_dvd_mul_left _ hv hf))
theorem bfu(h:Approx V W d y L M)(h':Approx V W d (y+1) R S)
  (hv:¬Polynomial.X∣V):L*S=M*R:=by
 obtain⟨_,hl,hm,h₀⟩:=h
 obtain⟨_,hr,hs,h₁⟩:=h'
 exact bfv hv h₀ ((pow_dvd_pow _ (by omega:2*y≤2*(y+1))).trans h₁)
  (by omega) (by omega)
theorem bfx(h:Approx V W d a L M)(hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hab:a≤b)(all:∀y,a≤y→y≤b→ ∃U T,Approx V W d y U T):
  ∃U T,Approx V W d b U T∧L*T=M*U:=by
 induction b,hab using Nat.le_induction with
 | base=>exact⟨L,M,h,mul_comm ..⟩
 | succ k ha ih=>
  obtain⟨U,T,hk,he⟩:=ih (fun y hy hy'=>all y hy (Nat.le_succ_of_le hy'))
  obtain⟨U',T',h'⟩:=all (k+1) (Nat.le_succ_of_le ha) le_rfl
  have hf:=hk.bfu h' hv
  refine⟨U',T',h',?_⟩
  apply mul_left_cancel₀ (hk.nonzero hv hw).1
  linear_combination L*hf+U'*he
end Approx
theorem atV{L M:Polynomial E}(hl:L≠0)(hm:M≠0):
  ∃C A B:Polynomial E,C≠0∧A≠0∧B≠0 ∧
   IsCoprime A B∧L=C*A∧M=C*B:=by
 let C:=GCDMonoid.gcd L M
 have hc:C≠0:=gcd_ne_zero_of_right hm
 refine⟨C,L/C,M/C,hc,left_div_gcd_ne_zero hl,right_div_gcd_ne_zero hm,
  isCoprime_div_gcd_div_gcd hm,?_,?_⟩
 · exact(EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_left L M)).symm
 · exact(EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_right L M)).symm
theorem bfr(hc:IsCoprime A B)(ha:A≠0)(h:A*M=B*L):
  ∃C:Polynomial E,L=C*A∧M=C*B:=by
 have hd:A∣L:=hc.dvd_of_dvd_mul_left (by rw[←h];exact dvd_mul_right _ _)
 obtain⟨C,hC⟩:=hd
 refine⟨C,hC.trans (mul_comm _ _),?_⟩
 apply mul_left_cancel₀ ha
 rw[h,hC]
 ring
structure Primitive(V W:Polynomial E) (d x n:ℕ) where
 A:Polynomial E
 B:Polynomial E
 ak2:A≠0
 auE:B≠0
 gcd:IsCoprime A B
 aj7:A.natDegree≤x+d
 aj8:B.natDegree+d≤x
 full:A.natDegree=x+d∨B.natDegree+d=x
 adO:Polynomial.X^n∣V*A+W*B
theorem bfq(hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hab:a≤b)(all:∀y,a≤y→y≤b→ ∃U T,Approx V W d y U T):
  ∃x,d≤x∧x<a∧Nonempty (Primitive V W d x (b+x)):=by
 obtain⟨L,M,h⟩:=all a le_rfl hab
 obtain⟨R,S,hb,he⟩:=h.bfx hv hw hab all
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨hr,hs⟩:=hb.nonzero hv hw
 obtain⟨C,A,B,hc,ha,hb',cop,hL,hM⟩:=atV hl hm
 have h':A*S=B*R:=by
  apply mul_left_cancel₀ hc
  rw[←mul_assoc, ←mul_assoc, ←hL, ←hM]
  exact he
 obtain⟨C',hR,hS⟩:=bfr cop ha h'
 have hc':C'≠0:=by
  intro h0
  apply hr
  rw[hR,h0,zero_mul]
 obtain⟨_,h₁,h₂,_⟩:=h
 obtain⟨_,h₃,h₄,h₅⟩:=hb
 rw[hL,natDegree_mul hc ha] at h₁
 rw[hM,natDegree_mul hc hb'] at h₂
 rw[hR,natDegree_mul hc' ha] at h₃
 rw[hS,natDegree_mul hc' hb'] at h₄
 let x:=max (A.natDegree-d) (B.natDegree+d)
 have hx:x=max (A.natDegree-d) (B.natDegree+d):=rfl
 refine⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by omega,?_⟩⟩⟩
 apply auF hc' (by omega:C'.natDegree+(b+x)≤2*b)
 rw[show C'*(V*A+W*B)=V*R+W*S by rw[hR,hS];ring]
 exact h₅
namespace Primitive
variable{x:ℕ}(p:Primitive V W d x n)
theorem kernel(hv:¬Polynomial.X∣V)(hprec:2*x+k≤n)(hk:0<k):
  (L.natDegree<x+d+k∧M.natDegree+d<x+k ∧
   Polynomial.X^(2*x+k)∣V*L+W*M)↔
  ∃C:Polynomial E,C.natDegree<k∧L=C*p.A∧M=C*p.B:=by
 have hd:=p.aj8
 have ha:=p.aj7
 have hc:=(pow_dvd_pow Polynomial.X hprec).trans p.adO
 constructor
 · rintro ⟨hl,hm,hf⟩
   have ray:p.A*M=p.B*L:=bfv hv hc hf (by omega) (by omega)
   obtain⟨C,hL,hM⟩:=bfr p.gcd p.ak2 ray
   refine⟨C,?_,hL,hM⟩
   by_cases hC:C=0
   · simpa[hC] using hk
   rw[hL,natDegree_mul hC p.ak2] at hl
   rw[hM,natDegree_mul hC p.auE] at hm
   have:=p.full
   omega
 · rintro ⟨C,hC,rfl,rfl⟩
   refine⟨natDegree_mul_le.trans_lt (by omega),?_,?_⟩
   · have h':(C*p.B).natDegree≤C.natDegree+p.B.natDegree:=natDegree_mul_le
     omega
   · rw[show V*(C*p.A)+W*(C*p.B)=C*(V*p.A+W*p.B) by ring]
     exact dvd_mul_of_dvd_right hc _
end Primitive
end aaa
end
end
/- AsterTable71 -/
section
/-! Coefficient matrices of Taylor approximants, with an exact description
of the rectangular kernel by shifted copies of one polynomial pair. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Matrix Finset
open scoped Classical
abbrev Col(a b:ℕ):=Fin a ⊕ Fin b
def index{a b:ℕ}:Col a b→ℕ:=Sum.elim Fin.val Fin.val
variable{R:Type} [CommRing R]{a b m k d n x:ℕ}
def alu(V W:Polynomial R)(i:ℕ):Col a b→R:=
 Sum.elim (fun j=>(V*Polynomial.X^(j:ℕ)).coeff i)
  (fun j=>(W*Polynomial.X^(j:ℕ)).coeff i)
def alV(V W:Polynomial R)(a b m:ℕ):Matrix (Fin m) (Col a b) R:=
 Matrix.of fun i=>alu V W i
def square(V W:Polynomial R)(a b:ℕ):Matrix (Col a b) (Col a b) R:=
 Matrix.of fun i=>alu V W (finSumFinEquiv i)
def akC(v:Col a b→R):=Polynomial.ofFn a (v ∘ Sum.inl)
def alh(v:Col a b→R):=Polynomial.ofFn b (v ∘ Sum.inr)
theorem row_sum(V:Polynomial R)(i:ℕ)(v:Fin a→R):
  ∑j:Fin a,(V*Polynomial.X^(j:ℕ)).coeff i*v j =
   (V*Polynomial.ofFn a v).coeff i:=by
 rw[ofFn_eq_sum_monomial,mul_sum,finsetSum_coeff]
 apply sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,mul_comm (C _), ←mul_assoc,coeff_mul_C]
theorem bft(V W:Polynomial R)(i:ℕ)(v:Col a b→R):
  alu V W i ⬝ᵥ v=(V*akC v+W*alh v).coeff i:=by
 rw[dotProduct,Fintype.sum_sum_type,coeff_add]
 exact congrArg₂ (· + ·) (row_sum V i (v ∘ Sum.inl)) (row_sum W i (v ∘ Sum.inr))
theorem bfy{v:Col a b→R}(hl:akC v=0)(hr:alh v=0):
  v=0:=by
 have h₁:v ∘ Sum.inl=0:=injective_ofFn a (hl.trans (ofFn_zero a).symm)
 have h₂:v ∘ Sum.inr=0:=injective_ofFn b (hr.trans (ofFn_zero b).symm)
 funext j
 cases j with
 | inl j=>exact congrFun h₁ j
 | inr j=>exact congrFun h₂ j
theorem alW(V W:Polynomial R)(v:Col a b→R):
  alV V W a b m *ᵥ v=0↔
   Polynomial.X^m∣V*akC v+W*alh v:=by
 rw[X_pow_dvd_iff]
 constructor
 · intro h j hj
   rw[←bft]
   exact congrFun h (⟨j,hj⟩:Fin m)
 intro h
 funext i
 exact(bft _ _ i _).trans (h i i.isLt)
theorem awK(V W:Polynomial R)(v:Col a b→R):
  square V W a b *ᵥ v=0↔
   Polynomial.X^(a+b)∣V*akC v+W*alh v:=by
 rw[X_pow_dvd_iff]
 constructor
 · intro h j hj
   obtain⟨i,hi⟩:=(finSumFinEquiv (m:=a) (n:=b)).surjective ⟨j,hj⟩
   have hh:alu V W (finSumFinEquiv i) ⬝ᵥ v=0:=congrFun h i
   rw[bft,hi] at hh
   exact hh
 intro h
 funext i
 exact(bft _ _ (finSumFinEquiv i) _).trans (h _ (finSumFinEquiv i).isLt)
theorem bfw(V:Polynomial R)(v:Fin k→R):
  (Matrix.of (fun i:Fin a=>fun j:Fin k=>
   (V*Polynomial.X^(j:ℕ)).coeff i)) *ᵥ v=toFn a (V*Polynomial.ofFn k v):=by
 funext i
 exact row_sum V i v
def alx(A B:Polynomial R)(a b k:ℕ):Matrix (Col a b) (Fin k) R:=
 Matrix.of (Sum.elim
  (fun i j=>(A*Polynomial.X^(j:ℕ)).coeff i)
  (fun i j=>(B*Polynomial.X^(j:ℕ)).coeff i))
theorem alb(A B:Polynomial R)(v:Fin k→R)(h:A.natDegree+k≤a):
  akC (alx A B a b k *ᵥ v)=A*Polynomial.ofFn k v:=by
 by_cases hk:k=0
 · subst k
   have hh:v=0:=Subsingleton.elim _ _
   simp[hh,akC]
 unfold akC
 change Polynomial.ofFn a ((Matrix.of fun i:Fin a=>fun j:Fin k=>
  (A*Polynomial.X^(j:ℕ)).coeff i) *ᵥ v)=_
 rw[bfw]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
theorem alc(A B:Polynomial R)(v:Fin k→R)(h:B.natDegree+k≤b):
  alh (alx A B a b k *ᵥ v)=B*Polynomial.ofFn k v:=by
 by_cases hk:k=0
 · subst k
   have hh:v=0:=Subsingleton.elim _ _
   simp[hh,alh]
 unfold alh
 change Polynomial.ofFn b ((Matrix.of fun i:Fin b=>fun j:Fin k=>
  (B*Polynomial.X^(j:ℕ)).coeff i) *ᵥ v)=_
 rw[bfw]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
section
variable{E:Type} [Field E]{V W:Polynomial E}{y:ℕ}
theorem avi(hy:d<y)(hs:(square V W (y+d) (y-d)).det=0):
  ∃L M,Approx V W d y L M:=by
 obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hs
 rw[awK,show y+d+(y-d)=2*y by omega] at h
 refine⟨akC v,alh v,?_,ofFn_natDegree_lt (by omega) _,?_,h⟩
 · by_contra! hn
   exact hv (bfy hn.1 hn.2)
 · have he:(alh v).natDegree<y-d:=ofFn_natDegree_lt (by omega) _
   omega
theorem amT{l u:ℕ}(hd:d<l)(h:l≤u)
  (hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hs:∀y,l≤y→y≤u→(square V W (y+d) (y-d)).det=0):
  ∃x,d≤x∧x<l∧Nonempty (Primitive V W d x (u+x)):=
 bfq hv hw h (fun y hl hu=>
  avi (hd.trans_le hl) (hs y hl hu))
end
end aaa
end
end
/- AsterStack71 -/
section
/-! A rectangular system with prescribed kernel has a common nonzero multiplier
on all determinants obtained by adjoining exactly as many rows as its nullity. -/
noncomputable section
namespace aaa
open Matrix Module
open scoped Classical
variable{I J U E R:Type} [Fintype I][Fintype J][Fintype U]
 [DecidableEq I][DecidableEq J][CommRing R][Field E]
def alH(e:(I ⊕ J) ≃ U)(M:Matrix I U R)(N:Matrix J U R):R:=
 ((fromRows M N).submatrix id e).det
theorem alK(e:(I ⊕ J) ≃ U)
  (M:Matrix I U E)(A:Matrix U J E)
  (H:∀v,M *ᵥ v=0↔ ∃w,A *ᵥ w=v)
  (Hin:∀v,A *ᵥ v=0→v=0):
  ∃c:E,c≠0∧ ∀N:Matrix J U E,alH e M N=c*(N*A).det:=by
 have ker:LinearMap.ker M.mulVecLin=LinearMap.range A.mulVecLin:=by
  ext v
  exact H v
 have surj:Function.Surjective M.mulVec:=by
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hd:=M.mulVecLin.finrank_range_add_finrank_ker
  have hp:=A.mulVecLin.finrank_range_le
  have ht:=Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw[ker,Module.finrank_pi] at hd
  rw[Module.finrank_pi] at hp ht ⊢
  have he:=Fintype.card_congr e
  rw[Fintype.card_sum] at he
  omega
 obtain⟨B,hB⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
 have hA:M*A=0:=by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw[zero_mulVec,←mulVec_mulVec]
  exact(H _).mpr ⟨_,rfl⟩
 let T:=(fromCols B A).submatrix e id
 have hT:T.det≠0:=by
  intro hd
  obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hx:fromCols B A *ᵥ v=0:=by
   funext i
   obtain⟨j,rfl⟩:=e.surjective i
   exact congrFun h j
  rw[fromCols_mulVec] at hx
  have h1:=congrArg (fun z=>M *ᵥ z) hx
  change M *ᵥ (_+_)=M *ᵥ 0 at h1
  rw[mulVec_add,mulVec_mulVec,mulVec_mulVec,hA,hB,one_mulVec,
   zero_mulVec,add_zero,mulVec_zero] at h1
  rw[h1,mulVec_zero,zero_add] at hx
  have h2:=Hin _ hx
  apply hv
  funext i
  cases i with
  | inl i=>exact congrFun h1 i
  | inr j=>exact congrFun h2 j
 refine⟨T.det⁻¹,inv_ne_zero hT,fun N=> ?_⟩
 apply mul_left_cancel₀ hT
 rw[←mul_assoc,mul_inv_cancel₀ hT,one_mul]
 rw[mul_comm,alH,←Matrix.det_mul]
 unfold T
 rw[submatrix_mul_equiv,submatrix_id_id,fromRows_mul_fromCols,hB,hA,
  det_fromBlocks_zero₁₂,det_one,one_mul]
end aaa
end
end
end
end
section
end
