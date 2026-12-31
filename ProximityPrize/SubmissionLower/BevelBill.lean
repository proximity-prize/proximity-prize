import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.Arc025
import ProximityPrize.SubmissionLower.BevelSieve
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- SlopeCharge
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}

variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open Banner
variable{v₀:Coord→Form k}{T:Labels k}{S:Axis k}{z:k}

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}


def supplement(m e v j:ℕ):=m+v*(j-9)-e*j


theorem credit_total{L:ℕ}(hs:(∑i∈J,μ i)+δ=L+γ)
  (hr:36449≤(∑i∈J,(μ i-9))+δ)
  (hb:b+e*(L+γ)=m*J.card+h*a+v*36449)
  (hv:v≤e):
  b+(e-v)*δ≤h*a+∑i∈J,supplement m e v (μ i):=by
 have hsum:(∑_i∈J,m)+(∑i∈J,v*(μ i-9)) ≤
   (∑i∈J,supplement m e v (μ i))+∑i∈J,e*μ i:=by
  rw[←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold supplement;omega)
 rw[sum_const,smul_eq_mul,mul_comm J.card,←mul_sum,←mul_sum] at hsum
 have hh:=Nat.mul_le_mul_left v hr
 rw[mul_add] at hh
 rw[←hs,mul_add] at hb
 rw[Nat.sub_mul]
 have:=Nat.mul_le_mul_right δ hv
 omega


variable{σ:ι→ℕ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx



end Hit
end Aster71.Sprig
end
end
section
-- TiltReserve
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
variable{ξ χ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable{L₀ L₁ t₀:ℕ}
variable{ι:Type}{pin msg:ι→k}

variable{μ:ι→ℕ}

def Balance[Fintype ι](L:ℕ)(μ:ι→ℕ):=
 ∀M,M*178305≤(∑i,(M-μ i))+L

theorem unmarked[CharP k 2130706433][Fintype ι](hi:Function.Injective pin)
  {P:Polynomial k}(hp:P.natDegree≤d){J:Finset ι}
  (hs:∀i∈J,P.eval (pin i)=msg i)(hc:J.card=178305)
  (hμ:∀i,Precision (pin i) (msg i) H (μ i))
  (hn:eval (state P) H≠0):Balance (altitude d H) μ:=by
 have hr:=(roots_bound (J:=J) (μ:=μ) hi hn
  (fun i h=>read_order (hs i h) (hμ i).divides)).trans (read_degree hp H)
 intro M
 have h:=sum_shortfall J μ 1 M
 rw[hc,one_mul] at h
 simp only[one_mul] at h
 exact h.trans (Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)) hr)


def payAt(m e ξ j:ℕ):=Sprig.supplement (m-ξ) e (5*ξ) j

theorem payAt_le(ht:5*ξ≤e)(m j:ℕ):payAt m e ξ j≤ m:=by
 unfold payAt Sprig.supplement
 have:=Nat.mul_le_mul ht (Nat.sub_le j 9)
 omega

def quota(χ b M:ℕ):=
 if 2≤M∧M≤7 then
  if χ=5∧M=7 then 1441783 else (M-1)*178305+2*131071
 else if M=8 then
  if χ=2 then 1572854
  else if χ=3 then 1463217
  else if b≤10 then 1441783 else 0
 else if M=9 then
  if χ=3∨χ=5 then 1678100
  else if χ=0 then 1594288 else 0
 else 0

def enhanced(χ b M L₁ g h:ℕ):=
 let d:=131071+h
 max (if b=11∧χ%10=0∧L₁=12∧M=9 then 618812+8*d else 0) (max (if b=11∧χ%10=0∧L₁=11∧M=9 then 6*178305+83839+4*d else 0) (max (if χ=18∧M=9 then 1416006+2*d else 0)
  (max (if χ=17∧M=9 then min (262144+178305+9*d) (178305+11*d) else 0)
  (max (if χ=17∧M=10 then 524286+10*d else 0)
  (max (if b=8∧M=8 then 6*178305+3*d else 0) (max (if b=9∧χ=26∧M=8 then 6*178305+3*d else 0)
  (max (if b=9∧χ=27∧M=7 then 262144+9*d else 0)
  (max (if b=10∧χ=26∧M=10 then 524288+10*d else 0)
  (max (if b=10∧χ=26∧M=8 then 524286+8*d else 0)
  (max (if b=10∧χ=27∧M=9 then 524288+9*d else 0)
  (max (if b=10∧χ=28∧M=8 then 262144+10*d else 0)
  (max (if b=10∧χ=28∧M=9 then 3*178305+83839+8*d else 0)
  (max (if b=10∧χ=29∧M=10 then 524288+10*d else 0)
  (max (if b=10∧χ=29∧M=9 then 3*178305+83839+8*d else 0)
  (max (if b=10∧χ=29∧M=8 then 6*178305+3*d else 0)
  (max (if b=12∧g=3∧χ=14∧M=10 then 524286+10*d else 0)
  (max (if b=12∧g=3∧χ=16∧M=9 then 524286+9*d else 0)
  (max (if χ<20 then M*178305 else 0)
  (max (if 2≤M∧M≤7 then (M-1)*178305+2*d else 0)
  (max (if M=8∧b≤10 then 262144+9*d else 0)
  (max (if 4≤g∧b-3≤M∧b≤13 then 262144+(b-1)*d else 0)
  (max (if M=9∧b=12∧(3≤g∨χ=25) then min (262144+178305+9*d) (178305+11*d) else 0)
  (max (if M=8∧χ%10=1 then 262144+10*d else 0)
  (max (if M=9∧χ%10=3 then 2*262144+5*178305+2*d else 0)
  (max (if M=9∧χ%10=0 then 6*178305+4*d else 0)
  (max (if 5≤g∧b-4≤M then 262144+(b-1)*d else 0)
  (max (if 6≤g∧b-5≤M then 262144+b*d else 0)
  (max (if 5≤g∧b-2≤M∧b≤12 then 262144+b*d else 0)
  (if g=6∧b-1≤M∧b≤11 then 2*262144+b*d else 0)))))))))))))))))))))))))))))

def spill(χ b M g:ℕ):=
 let u:=if χ≤31 then 6 else 7
 max (if u=6∧b≤11 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0) (max (if χ%2=1 then M*178305 else 0)
  (max (if u≤g+1∧b<M+g then 262144+(b+g-u)*131071 else 0)
   (if u=6∧4≤g∧b≤13∧b≤M+3 then 262144+(b-1)*131071 else 0)))

def baseCredit(χ b M L₁ x y h:ℕ):=
 if χ<10 then quota χ b M else if 30≤χ then spill χ b M (if x<y then L₁-b else 0) else enhanced χ b M L₁ (if x<y then L₁-b else 0) h

theorem baseCredit_up(χ b M L₁ x y h:ℕ):
  baseCredit χ b M L₁ x y 0≤baseCredit χ b M L₁ x y h:=by
 unfold baseCredit
 split
 · exact le_rfl
 split
 · exact le_rfl
 generalize (if x<y then L₁-b else 0)=g
 unfold enhanced
 dsimp only
 repeat' apply max_le_max
 all_goals split<;>first | exact le_rfl | gcongr<;>omega

def optLine(χ M:ℕ):ℕ:=
 let u:=χ/100
 (if M=8 then u else if M=9 then u/100000000 else if M=10 then u/10000000000000000
  else if M=11 then u/1000000000000000000000000 else 0)%100000000

def credit(χ b M L₁ x y h:ℕ):=
 if χ<100 then baseCredit χ b M L₁ x y h
 else max (baseCredit (χ%100) b M L₁ x y h) (optLine χ M/16+(optLine χ M%16)*h)
theorem credit_up(χ b M L₁ x y h:ℕ):
  credit χ b M L₁ x y 0≤credit χ b M L₁ x y h:=by
 unfold credit
 split
 · exact baseCredit_up ..
 exact max_le_max (baseCredit_up ..) (by rw[Nat.mul_zero];omega)

def Savings[Fintype ι](χ b _u L _h L₁ x y:ℕ)(μ:ι→ℕ):=
 (∀M,credit χ b M L₁ x y _h≤(∑i,(M-μ i))+L) ∧
 (χ=31→ b=11→3145704≤(∑i,(9-μ i))+(∑i,(8-μ i))+L+L)

/-- Single-order tickets keep order eight for their second estimate.
For two orders, write the auxiliary order followed by two digits for the main order. -/
def mainOrder(M:ℕ):=M%100
def bonusOrder(M:ℕ):=if M<100 then 8 else M/100%100
/-- The next two digits store a third order. The higher digits store its weight.
This weight vanishes for single and double tickets. -/
def extraOrder(M:ℕ):=M/10000%100
def extraWeight(M:ℕ):=M/1000000

def Pays(χ b u L h L₁ x y M v V r:ℕ):=
 ∀{ι:Type} [Fintype ι] {μ:ι→ℕ},Savings χ b u L h L₁ x y μ →
  262144*r≤v*(∑i,(mainOrder M-μ i))+V*(∑i,(bonusOrder M-μ i))+extraWeight M*(∑i,(extraOrder M-μ i))

structure Sliding(χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀
 localFee:∃M v V r,Pays χ b u L h L₁ (L₀-L₁) (a-b+(w-u)) M v V r ∧
  ∀j≤b+u, ∃U Z₀ P T R,L₀≤U∧z≤Z₀∧q₀≤P∧t₀≤T∧r₀≤R∧T≤Z₀∧R≤P ∧
   (∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (Z₀-T) (P-R) n) ∧
   bill a w Z₀ P U (payAt m e ξ j)+v*(mainOrder M-j)+V*(bonusOrder M-j)+extraWeight M*(extraOrder M-j)≤δ+r +
    bill (a-b) (w-u) (Z₀-T) (P-R) (U-L₁) (payAt m e ξ j-j)

variable[Fintype ι]{δ L Ht:ℕ}
theorem reserve_sliding[CharP k 2130706433](h:Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
  (bal:Savings χ H.totalDegree (Raw.index H) L Ht L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ d n):=by
 obtain⟨M,v,V,r,cap,fee⟩:=h.localFee
 choose U Z₀ P A B hu hz hp₀ htq hr htz hrp hhigh hfee using fun i=>fee (μ i) (contact_bound hH (hp i).divides)
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (Z₀ i-A i) (P i-B i) (U i-L₁) (payAt m e ξ (μ i))
 let T (i:ι):=Image (pin i) (payAt m e ξ (μ i)) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (Z₀ i-A i) (P i-B i) (U i-L₁) (payAt m e ξ (μ i))
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((stock k a w z q₀ L₀ d n).map (f i)) +
   (v*(mainOrder M-μ i)+V*(bonusOrder M-μ i)+extraWeight M*(extraOrder M-μ i))≤δ+r:=by
  have hv:=payAt_le h.limit m (μ i)
  obtain⟨u,hcap,hb⟩:=hhigh i
  have hcut:stock k a w z q₀ L₀ d n≤frame k a w (Z₀ i) (P i) (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=joint_box.mp (stock_le hF)
   exact joint_box.mpr ⟨h₁,h₂,h₃.trans (hz i),h₄.trans (hp₀ i),h₅.trans (hu i)⟩
  have hwide:H∈frame k H.totalDegree (Raw.index H) (A i) (B i) L₁:=by
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=joint_box.mp hh
   exact joint_box.mpr ⟨h₁,h₂,h₃.trans (htq i),h₄.trans (hr i),h₅⟩
  have hh':=modTest_boundC (H:=H) hwide
   h.size h.width (htz i) (hrp i) (h.sloped.trans (hu i)) (hp i) hb (show payAt m e ξ (μ i)-μ i≤u by omega)
   (stock k a w z q₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 have bound:=cap bal
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Aster71.Bevel
end
end
-- CrestScale
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section CrestScale
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def uniform(α:k):Form k →ₐ[Polynomial k] Form k:=
 aeval fun i:Coord=>lineX α^2*xx i

def crown(α β:k):Form k →ₐ[Polynomial k] Form k:=
 aeval ![lineX α*cc (Polynomial.C β)+xx 0+lineX α*xx 1 +
  lineX α^2*xx 2+lineX α^3*xx 3,xx 0,-2*xx 1,6*xx 2]

theorem uniform_X(α:k)(i:Coord):uniform α (xx i)=lineX α^2*xx i:=aeval_X _ _

theorem crown_X(α β:k)(i:Coord):
  crown α β (xx i)= ![lineX α*cc (Polynomial.C β)+xx 0+lineX α*xx 1 +
   lineX α^2*xx 2+lineX α^3*xx 3,xx 0,-2*xx 1,6*xx 2] i:=aeval_X _ _

theorem uniform_front(α β:k)(i:Coord):
  uniform α (crown α β (xx i))=lineX α^slope i*tube α β (xx i):=by
 rw[crown_X,tube_X]
 fin_cases i<;>simp[uniform_X,lead,slope,lineX,algHom_C,map_ofNat]<;>ring

theorem uniform_mono(α:k)(x:Shape)(P:Polynomial k):
  uniform α (monomial x P)=monomial x (localX α^(2*x.degree)*P):=by
 have he: ∑i:Coord,2*x i=2*x.degree:=by rw[deg_eq];simp[Fin.sum_univ_succ];ring
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (uniform α),uniform_X,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,lineX,map_pow]
 ring

theorem uniform_coeff(α:k)(F:Form k)(x:Shape):
  (uniform α F).coeff x=localX α^(2*x.degree)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [uniform_mono,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]

theorem straight_mono(α β:k)(x:Shape)(P:Polynomial k):
  uniform α (crown α β (monomial x P)) =
   lineX α^Finsupp.weight slope x*tube α β (monomial x P):=by
 have he: ∑i:Coord,slope i*x i=Finsupp.weight slope x:=by
  rw[slope_eq,deg_eq];simp[Fin.sum_univ_succ,slope];ring
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp only[map_mul,map_prod,map_pow,uniform_front,algHom_C,AlgHom.commutes,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he]
 ring

def leadingBox(α:k)(H:Form k):Form k:=
 ∑x∈H.support,lineX α^(topSlope H-Finsupp.weight slope x)*monomial x (H.coeff x)

theorem leading_scale(α β:k)(H:Form k):
  uniform α (crown α β (leadingBox α H))=lineX α^topSlope H*tube α β H:=by
 conv=>rhs;arg 2;rw[H.as_sum]
 rw[map_sum,mul_sum,leadingBox,map_sum,map_sum]
 refine sum_congr rfl fun x hx=> ?_
 have ht:Finsupp.weight slope x≤topSlope H:=
  Finset.le_sup (f:=fun x:Shape=>Finsupp.weight slope x) hx
 rw[map_mul,map_mul,straight_mono,←mul_assoc,map_pow,map_pow,lineX,algHom_C,algebraMap_eq,
  algHom_C,algebraMap_eq,←pow_add,Nat.sub_add_cancel ht]

theorem leading_order(h:lineX α^m∣tube α β H)(hy:2*y.degree<topSlope H+m):
  localX α∣(crown α β (leadingBox α H)).coeff y:=by
 have hp:lineX α^(topSlope H+m)∣uniform α (crown α β (leadingBox α H)):=by
  rw[leading_scale,pow_add];exact mul_dvd_mul (dvd_refl _) h
 have ht:=line_coeff.mp hp y
 rw[uniform_coeff] at ht
 have hd:=(pow_dvd_pow (localX α) hy).trans ht
 rw[pow_succ] at hd
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hd

end Aster71.Bevel
end
end CrestScale

section CrestRoot
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def collapsed(x:Shape):Shape:=
 Finsupp.single 0 (x 0+x 1)+Finsupp.single 1 (x 2)+Finsupp.single 2 (x 3)

theorem same_key(hs:Finsupp.weight slope x=Finsupp.weight slope y)
  (he:collapsed x=collapsed y):x=y:=by
 have a:=DFunLike.congr_fun he 0
 have b:=DFunLike.congr_fun he 1
 have c:=DFunLike.congr_fun he 2
 simp[collapsed] at a b c
 rw[slope_eq,slope_eq,deg_eq,deg_eq] at hs
 ext i
 fin_cases i<;>simp<;>omega

theorem collapsed_degree(x:Shape):(collapsed x).degree=x.degree:=by
 rw[deg_eq,deg_eq]
 simp[collapsed]

local notation "Ck" => MvPolynomial.C (σ:=Coord) (R:=k)
local notation "Xk" => MvPolynomial.X (R:=k) (σ:=Coord)

theorem crown_mono(α β:k)(x:Shape)(p:Polynomial k):
  MvPolynomial.map (Polynomial.evalRingHom α) (crown α β (monomial x p)) =
  monomial (collapsed x) (p.eval α*(-2:k)^(x 2)*6^(x 3)):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 have h₀:crown α β (xx 0)=lineX α*cc (Polynomial.C β)+xx 0+lineX α*xx 1 +
   lineX α^2*xx 2+lineX α^3*xx 3:=crown_X α β 0
 have h₁:crown α β (xx 1)=xx 0:=crown_X α β 1
 have h₂:crown α β (xx 2)= -2*xx 1:=crown_X α β 2
 have h₃:crown α β (xx 3)= 6*xx 2:=crown_X α β 3
 have h₄:(∏n:Coord,xx n^x n)=xx 0^x 0*xx 1^x 1*xx 2^x 2*xx 3^x 3:=by
  simp[Fin.prod_univ_succ,mul_assoc]
 rw[h₄]
 simp only[map_mul,map_pow,h₀,h₁,h₂,h₃,algHom_C,algebraMap_eq]
 simp[lineX,localX,map_ofNat,mul_pow]
 rw[←neg_mul,mul_pow,show(-2: MvPolynomial Coord k)=Ck (-2) by rw[map_neg,map_ofNat],
  show(6: MvPolynomial Coord k)=Ck 6 by rw[map_ofNat]]
 simp only[←map_pow,MvPolynomial.X_pow_eq_monomial,C_mul_monomial,monomial_mul_monomial,
  one_mul,mul_one,collapsed,Finsupp.single_add,add_assoc,mul_assoc]


theorem fold_at(hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)
  (α β:k):
  (MvPolynomial.map (Polynomial.evalRingHom α) (crown α β (leadingBox α H))).coeff (collapsed x)=
   (H.coeff x).eval α*(-2:k)^(x 2)*6^(x 3):=by
 let ρ:=MvPolynomial.map (σ:=Coord) (Polynomial.evalRingHom α)
 have hl:ρ (lineX α)=0:=by simp[ρ,lineX,localX]
 change (ρ _).coeff _=_
 rw[leadingBox,map_sum,map_sum,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem x hx]
 · rw[ht,Nat.sub_self,pow_zero,one_mul]
   exact(congrArg (fun f:MvPolynomial Coord k=>f.coeff (collapsed x))
    (crown_mono α β x (H.coeff x))).trans ((coeff_monomial _ _ _).trans (ite_eq_left rfl))
 intro y hy hn
 have hs:Finsupp.weight slope y≤topSlope H:=
  Finset.le_sup (f:=fun x:Shape=>Finsupp.weight slope x) hy
 rcases lt_or_eq_of_le hs with hv|hv
 · have h₀:ρ (crown α β (lineX α))=0:=by rw[lineX,algHom_C,algebraMap_eq];exact hl
   rw[map_mul,map_mul,map_pow,map_pow,h₀,zero_pow (Nat.sub_pos_of_lt hv).ne',zero_mul];simp
 rw[hv,Nat.sub_self,pow_zero,one_mul]
 have h₁:collapsed y≠collapsed x:=fun h=>hn (same_key (hv.trans ht.symm) h)
 unfold ρ
 rw[crown_mono,coeff_monomial]
 split<;>first | contradiction | rfl

theorem peak_zero[CharP k 2130706433](h:lineX α^m∣tube α β H)
  (hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)(hv:x 0< m):
  localX α∣H.coeff x:=by
 have hp:2*(collapsed x).degree<topSlope H+m:=by
  rw[collapsed_degree,←ht,slope_eq,deg_eq];omega
 have he:=leading_order h hp
 rw[localX,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at he ⊢
 have hh:=fold_at hx ht α β
 rw[MvPolynomial.coeff_map,Polynomial.coe_evalRingHom,he] at hh
 have hu:(2:k)≠0:=by
  rw[←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 2).mp (by decide)
 have hw:(6:k)≠0:=by
  rw[←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 6).mp (by decide)
 exact(mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hw))).resolve_right
  (pow_ne_zero _ (neg_ne_zero.mpr hu))

end Aster71.Bevel
end
end CrestRoot

section CrestBound
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]

theorem crest_bound(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)(hv:x 0< m)(d:ℕ):
  262144+d*x.degree≤(∑i,(m-μ i))+altitude d H:=by
 let v:=fun i=>if x 0<μ i then 1 else (0:ℕ)
 have hv':262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have hr:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht ‹_›
  rw[pow_zero];exact one_dvd _)
 have hh:=Raw.ceiling d H x hx
 omega


end Aster71.Bevel
end
end CrestBound
