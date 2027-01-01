import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.JetFacet
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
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
theorem excess_count{L:ℕ}(hs:(∑i∈J,μ i)+δ=L+γ)
  (hr:(∑i∈J,(min (μ i) 9-3))+4*d≤L)
  (hc:J.card=178286)(hd:d+γ=178286)(h₀:131071≤d):
  36449≤(∑i∈J,(μ i-9))+δ:=by
 have hsum:(∑i∈J,μ i)≤(∑i∈J,(μ i-9))+(∑i∈J,(min (μ i) 9-3))+∑_i∈J,(3:ℕ):=by
  rw[←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by omega)
 rw[sum_const,hc,smul_eq_mul] at hsum
 omega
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
theorem credit_contra{y q₀ r₀:ℕ}
  (hb:b+(e-v)*δ≤h*a+y)
  (hf:h*(a-i)+y≤q₀)(ht:q₀+r<b+(g+ε*δ)*r₀)
  (hj:g*r₀+h*i≤r)(hi:ε*r₀≤e-v):False:=by
 rw[add_mul,mul_right_comm ε] at ht
 have h₁:=Nat.mul_le_mul_right δ hi
 have h₂:h*a≤h*(a-i)+h*i:=by
  rw[←mul_add]
  exact Nat.mul_le_mul_left h (by omega)
 omega
variable{σ:ι→ℕ}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem cancel_paid(hl:Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈layer (archive pin msg (fun i=>σ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+(e-v)*δ≤D.natDegree*a+∑j∈J,σ j)
  (hx:x.degree≤n)(h₁:g*x.degree+D.natDegree*i≤r)(h₂:ε*x.degree≤e-v):
  (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0:=by
 by_contra he
 have ht:=trial_height hl.depth hx
  (hl.height_all ctx.degree ctx.reach (by rw[locator_degree,ctx.count])) hp.2 z i he
 have hg:=label_grid hp.1 z i
 have hv:=pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp.1 i
 have hu (j) (hj:j∈J):localX (pin j)^(σ j) ∣
   (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact trial_grid hl.depth hx
   (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
 exact credit_contra hb (trial_roots hd ctx.inj hs he hu hv) ht h₁ h₂
theorem here_paid(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈layer (archive pin msg (fun i=>σ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+(e-v)*δ≤D.natDegree*a+∑j∈J,σ j)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e-v):
  Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift hh he j
 refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.cancel_paid hl hd hz' hs hc hr hp hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem triangle_paid(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (localX (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hb:b+(e-v)*δ≤D.natDegree*a+∑j∈J,σ j)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e-v):
  towerSpace φ pin msg (fun i=>σ i) H D (S.swap l) l a w d b r ≤
   touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rw[SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
 exact ctx.here_paid hz hφ hh he hd hz' hs hc hr hT hb h₁ h₂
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
 ∀M,M*178286≤(∑i,(M-μ i))+L
theorem unmarked[CharP k 2130706433][Fintype ι](hi:Function.Injective pin)
  {P:Polynomial k}(hp:P.natDegree≤d){J:Finset ι}
  (hs:∀i∈J,P.eval (pin i)=msg i)(hc:J.card=178286)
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
  if χ=5∧M=7 then 1441783 else (M-1)*178286+2*131071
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
 max (if b=11∧χ%10=0∧L₁=12∧M=9 then 618812+8*d else 0) (max (if b=11∧χ%10=0∧L₁=11∧M=9 then 6*178286+83858+4*d else 0) (max (if χ=18∧M=9 then 1416006+2*d else 0)
  (max (if χ=17∧M=9 then min (262144+178286+9*d) (178286+11*d) else 0)
  (max (if χ=17∧M=10 then 524286+10*d else 0)
  (max (if b=8∧M=8 then 6*178286+3*d else 0) (max (if b=9∧χ=26∧M=8 then 6*178286+3*d else 0)
  (max (if b=9∧χ=27∧M=7 then 262144+9*d else 0)
  (max (if b=10∧χ=26∧M=10 then 524288+10*d else 0)
  (max (if b=10∧χ=26∧M=8 then 524286+8*d else 0)
  (max (if b=10∧χ=27∧M=9 then 524288+9*d else 0)
  (max (if b=10∧χ=28∧M=8 then 262144+10*d else 0)
  (max (if b=10∧χ=28∧M=9 then 3*178286+83858+8*d else 0)
  (max (if b=10∧χ=29∧M=10 then 524288+10*d else 0)
  (max (if b=10∧χ=29∧M=9 then 3*178286+83858+8*d else 0)
  (max (if b=10∧χ=29∧M=8 then 6*178286+3*d else 0)
  (max (if b=12∧g=3∧χ=14∧M=10 then 524286+10*d else 0)
  (max (if b=12∧g=3∧χ=16∧M=9 then 524286+9*d else 0)
  (max (if χ<20 then M*178286 else 0)
  (max (if 2≤M∧M≤7 then (M-1)*178286+2*d else 0)
  (max (if M=8∧b≤10 then 262144+9*d else 0)
  (max (if 4≤g∧b-3≤M∧b≤13 then 262144+(b-1)*d else 0)
  (max (if M=9∧b=12∧(3≤g∨χ=25) then min (262144+178286+9*d) (178286+11*d) else 0)
  (max (if M=8∧χ%10=1 then 262144+10*d else 0)
  (max (if M=9∧χ%10=3 then 2*262144+5*178286+2*d else 0)
  (max (if M=9∧χ%10=0 then 6*178286+4*d else 0)
  (max (if 5≤g∧b-4≤M then 262144+(b-1)*d else 0)
  (max (if 6≤g∧b-5≤M then 262144+b*d else 0)
  (max (if 5≤g∧b-2≤M∧b≤12 then 262144+b*d else 0)
  (if g=6∧b-1≤M∧b≤11 then 2*262144+b*d else 0)))))))))))))))))))))))))))))
def spill(χ b M g:ℕ):=
 let u:=if χ≤31 then 6 else 7
 max (if u=6∧b≤11 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0) (max (if χ%2=1 then M*178286 else 0)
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
section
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
end
section
set_option Elab.async false
set_option linter.all false
-- TiltCarry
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
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
section
variable[Fintype ι][CharP k 2130706433]
theorem archive_sliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i=>payAt m e ξ (μ i))
  (131071+h) (n+h*a)
 exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure Flexible(χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:Sliding χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolateSliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   DoubleCut.incrementC a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈DoubleCut.roofC φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hr (t:ℕ):=DoubleCut.roof_incrementC hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
  ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
  (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
  (fun _=>DoubleCut.roof_finiteC) (fun t _=>hr t)
  (fun P hP=>DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h=>(caps.mp (stock_le h)).1) (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end
end Aster71.Bevel
end
end
section
set_option Elab.async false
set_option linter.all false
-- TripleChain
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TripleChain
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem gone{i:Coord}(h:weightedTotalDegree Fin.val H< i.val):pd i H=0:=by
 apply pderiv_eq_zero_of_notMem_vars
 intro hx
 obtain⟨x,hx,hi⟩:=(mem_vars_iff_mem_support _).mp hx
 have he:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
 have he':Finsupp.weight Fin.val x< i.val:=lt_of_le_of_lt he h
 change Contact.ord x< i.val at he'
 rw[Contact.ord_eq] at he'
 rw[Finsupp.mem_support_iff] at hi
 fin_cases i<;>simp at hi he'<;>omega
theorem zero3(i j q:Coord)(hw:Raw.index H≤6)(hp:6< i.val+j.val+q.val):
  pd i (pd j (pd q H))=0:=by
 apply gone
 have h:=(weightedTotalDegree_pderiv_le_sub Fin.val j (pd q H)).trans
  (Nat.sub_le_sub_right ((weightedTotalDegree_pderiv_le_sub Fin.val q H).trans
   (Nat.sub_le_sub_right hw _)) _)
 exact h.trans_lt (by omega)
theorem lp(i:Coord)(n:ℕ):pd i (lineX α^n)=0:=by
 rw[lineX,←map_pow,pderiv_C]
theorem l1(i:Coord):pd i (lineX α)=0:=by rw[lineX,pderiv_C]
theorem numeral(i:Coord)(n:ℕ) [n.AtLeastTwo]:pd i (ofNat(n):Form k)=0:=by
 rw[←map_ofNat cc,pderiv_C]
theorem jet0_var(i:Coord):
  pd 0 (tube α β (xx i))=lineX α^1*tube α β (pd 0 (xx i))+tube α β (pd 1 (xx i)):=by
 fin_cases i<;>simp[tube_X,lead,lineX,pderiv_X,numeral]<;>ring
theorem jet0(P:Form k):
  pd 0 (tube α β P)=lineX α^1*tube α β (pd 0 P)+tube α β (pd 1 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  rw[hf,hg]
  ring
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  rw[hf,jet0_var]
  ring
theorem jet1_var(i:Coord):
  pd 1 (tube α β (xx i))=lineX α^2*tube α β (pd 0 (xx i))+(-2)*tube α β (pd 2 (xx i)):=by
 fin_cases i<;>simp[tube_X,lead,lineX,pderiv_X,numeral]<;>ring
theorem jet1(P:Form k):
  pd 1 (tube α β P)=lineX α^2*tube α β (pd 0 P)+(-2)*tube α β (pd 2 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  rw[hf,hg]
  ring
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  rw[hf,jet1_var]
  ring
theorem jet2_var(i:Coord):
  pd 2 (tube α β (xx i))=lineX α^3*tube α β (pd 0 (xx i))+6*tube α β (pd 3 (xx i)):=by
 fin_cases i<;>simp[tube_X,lead,lineX,pderiv_X,numeral]<;>ring
theorem jet2(P:Form k):
  pd 2 (tube α β P)=lineX α^3*tube α β (pd 0 P)+6*tube α β (pd 3 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  rw[hf,hg]
  ring
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  rw[hf,jet2_var]
  ring
theorem jet3_var(i:Coord):
  pd 3 (tube α β (xx i))=lineX α^4*tube α β (pd 0 (xx i)):=by
 fin_cases i<;>simp[tube_X,lead,lineX,pderiv_X,numeral]<;>ring
theorem jet3(P:Form k):
  pd 3 (tube α β P)=lineX α^4*tube α β (pd 0 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  rw[hf,hg]
  ring
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  rw[hf,jet3_var]
  ring
end Triple
end Aster71.Contact
end
end TripleChain
section TripleCrest
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
/-- This linear combination uses all third derivatives of jet weight six. -/
def crest(H:Form k):Form k:=
 -(8*pd 2 (pd 2 (pd 2 H))+72*pd 1 (pd 2 (pd 3 H))+108*pd 0 (pd 3 (pd 3 H)))
theorem crest_identity(hw:Raw.index H≤6):
  lineX α^2*tube α β (crest H) =
  lineX α^2*pd 1 (pd 1 (pd 1 (tube α β H)))
  + 6*lineX α^2*pd 0 (pd 1 (pd 2 (tube α β H)))
  - 6*lineX α*pd 1 (pd 1 (pd 2 (tube α β H)))
  - 6*lineX α*pd 0 (pd 2 (pd 2 (tube α β H)))
  - 6*lineX α*pd 0 (pd 1 (pd 3 (tube α β H)))
  + 3*pd 1 (pd 2 (pd 2 (tube α β H)))
  + 3*pd 1 (pd 1 (pd 3 (tube α β H)))
  + 6*pd 0 (pd 2 (pd 3 (tube α β H)))
  - lineX α^8*tube α β (pd 0 (pd 0 (pd 0 H))):=by
 have h1:=zero3 1 3 3 hw (by decide)
 have h2:=zero3 2 2 3 hw (by decide)
 have h3:=zero3 2 3 3 hw (by decide)
 simp only[crest,map_neg,map_add,map_mul,map_ofNat,jet0,jet1,jet2,jet3,pderiv_mul,
  numeral,lp,l1,zero_mul,add_zero,zero_add,pderiv_comm,h1,h2,h3,map_zero]
 ring1
theorem crest_drop(hw:Raw.index H≤6)(h:lineX α^m∣tube α β H):
  lineX α^(min m 8-2)∣tube α β (crest H):=by
 refine cancel_line (m:=min m 8) (w:=2) ?_
 rw[crest_identity hw]
 have h':=dvd_trans (pow_dvd_pow (lineX α) (min_le_left m 8)) h
 have hz (i j l:Coord):lineX α^(min m 8)∣pd i (pd j (pd l (tube α β H))):=
  partial_local _ (partial_local _ (partial_local _ h'))
 have ht (a b c:Coord) (s:Form k):
   lineX α^(min m 8)∣s*pd a (pd b (pd c (tube α β H))):=
  dvd_mul_of_dvd_right (hz _ _ _) _
 have hs (a b c:Coord) (s t:Form k):
   lineX α^(min m 8)∣s*t*pd a (pd b (pd c (tube α β H))):=ht _ _ _ _
 exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_add
  (ht 1 1 1 _) (hs 0 1 2 _ _)) (hs 1 1 2 _ _)) (hs 0 2 2 _ _)) (hs 0 1 3 _ _))
  (ht 1 2 2 _)) (ht 1 1 3 _)) (ht 0 2 3 _))
  (dvd_trans (pow_dvd_pow (lineX α) (min_le_right m 8)) (dvd_mul_right ..))
end Triple
end Aster71.Contact
end
end TripleCrest
end
section
set_option Elab.async false
set_option linter.all false
-- TripleRise
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TripleRise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
def iter(i:Coord)(n:ℕ)(H:Form k):Form k:=(pd i)^[n] H
@[simp] theorem iter_zero (i:Coord) (H:Form k):iter i 0 H=H:=rfl
theorem iter_next(i:Coord)(n:ℕ)(H:Form k):
  iter i (n+1) H=iter i n (pd i H):=by rw[iter,Function.iterate_succ_apply];rfl
theorem iter_more(i:Coord)(n:ℕ)(H:Form k):
  iter i (n+1) H=pd i (iter i n H):=by rw[iter,Function.iterate_succ_apply'];rfl
theorem iter_pd(i j:Coord)(n:ℕ)(H:Form k):
  iter i n (pd j H)=pd j (iter i n H):=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[iter_more,ih,pderiv_comm i j,iter_more]
theorem iter_plus(i:Coord)(n:ℕ)(F G:Form k):
  iter i n (F+G)=iter i n F+iter i n G:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[iter_more,ih,map_add,iter_more,iter_more]
theorem iter_factor(i:Coord)(n:ℕ)(x:Polynomial k)(F:Form k):
  iter i n (cc x*F)=cc x*iter i n F:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[iter_more,ih,pderiv_C_mul,iter_more]
theorem iter_jet(n:ℕ)(H:Form k):
  iter 0 (n+1) (tube α β H) =
   lineX α*iter 0 n (tube α β (pd 0 H))+iter 0 n (tube α β (pd 1 H)):=by
 rw[iter_next,jet0,pow_one,iter_plus,lineX,iter_factor]
theorem iter_clean(i:Coord)(n:ℕ)(h:lineX α^m∣F):lineX α^m∣iter i n F:=by
 induction n with
 | zero=>exact h
 | succ n ih=>rw[iter_more];exact partial_local i ih
theorem index_lo(i:Coord)(ho:Raw.index H≤r):Raw.index (pd i H)≤r-i.val:=
 (weightedTotalDegree_pderiv_le_sub Fin.val i H).trans (Nat.sub_le_sub_right ho _)
theorem rise(n r:ℕ)(H:Form k)(ho:Raw.index H≤r):
  ∃B:Form k,lineX α^r*iter 0 n (tube α β H) =
   lineX α^n*((n.choose r:Form k)*tube α β (iter 0 (n-r) (iter 1 r H))+lineX α*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp⟩
  | succ r=>exact⟨lineX α^r*tube α β H,by simp[pow_succ'];ring⟩
 | succ n ih=>
  have h0:Raw.index (pd 0 H)≤r:=index_lo 0 ho
  rw[iter_jet]
  cases r with
  | zero=>
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho (by decide))
   obtain⟨B,hB⟩:=ih 0 _ h0
   have he:iter 0 n (0:Form k)=0:=by
    clear ih hB
    induction n with
    | zero=>rfl
    | succ n ih=>rw[iter_more,ih,map_zero]
   refine⟨B,?_⟩
   simp only[h1,map_zero,he,Nat.choose_zero_right,Nat.cast_one,iter_zero,Nat.sub_zero,pow_zero,
    one_mul,add_zero] at hB ⊢
   rw[hB,iter_next,pow_succ']
   ring
  | succ r=>
   have h1:Raw.index (pd 1 H)≤r:=(index_lo 1 ho).trans (by simp)
   obtain⟨B,hB⟩:=ih (r+1) _ h0
   obtain⟨C',hC⟩:=ih r _ h1
   refine⟨B+C',?_⟩
   rw[mul_add,show lineX α^(r+1)*(lineX α*iter 0 n (tube α β (pd 0 H))) =
    lineX α*(lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
    hB,pow_succ' (lineX α) r,mul_assoc,hC,
    Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,iter_next 1 r H]
   rw[iter_pd 1 0 (r+1) H,iter_next 1 r H,←iter_next 0]
   by_cases hl:r<n
   · rw[show n-(r+1)+1=n-r by omega,pow_succ' (lineX α) n]
     ring
   rw[Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero,pow_succ' (lineX α) n]
   ring
end Triple
end Aster71.Contact
end
end TripleRise
section QuadHead
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem zero4(i j q z:Coord)(hw:Raw.index H≤6)
  (hp:6< i.val+j.val+q.val+z.val)(hl:0< i.val):
  pd i (pd j (pd q (pd z H)))=0:=by
 apply gone
 have h:=index_lo j (index_lo q (index_lo z hw))
 exact h.trans_lt (by omega)
def fourth(H:Form k):Form k:=
  24*pd 1 (pd 1 (pd 2 (pd 2 (H)))) +
  32*pd 0 (pd 2 (pd 2 (pd 2 (H)))) +
  24*pd 1 (pd 1 (pd 1 (pd 3 (H)))) +
  288*pd 0 (pd 1 (pd 2 (pd 3 (H)))) +
  216*pd 0 (pd 0 (pd 3 (pd 3 (H))))
end Triple
end Aster71.Contact
end
end QuadHead
end
section
set_option Elab.async false
set_option linter.all false
-- TriplePeak
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TriplePeak
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
/-- Leading coefficients of the repeated horizontal derivatives vanish. -/
def Sharp(α β:k)(F:Form k)(r N:ℕ):=
 ∀n≤N,lineX α^(n+1)∣lineX α^r*iter 0 n (tube α β F)
theorem from_order(h:lineX α^m∣F)(hl:n< m+r):
  lineX α^(n+1)∣lineX α^r*iter 0 n F:=by
 apply dvd_trans (pow_dvd_pow (lineX α) (show n+1≤r+m by omega))
 rw[pow_add]
 exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
theorem ready(h:lineX α^m∣tube α β H)(hl:n< m+r):Sharp α β H r n:=
 fun _ hi=>from_order h (lt_of_le_of_lt hi hl)
variable[CharP k 2130706433]
theorem small_unit(hp:0<n)(hc:n<2130706433):IsUnit (n:Form k):=by
 have hh:(n:k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 n).not.mpr
  (Nat.not_dvd_of_pos_of_lt hp hc)
 simpa only[map_natCast] using (isUnit_iff_ne_zero.mpr hh).map ((cc).comp Polynomial.C)
theorem strip_unit(hu:IsUnit F)(h:H∣F*G):H∣G:=by
 obtain⟨q,hq⟩:=hu.exists_left_inv
 have ht:=dvd_mul_of_dvd_right h q
 rwa[←mul_assoc,hq,one_mul] at ht
theorem at_top(hr:Raw.index H≤r)(hn:n≤14)(hi:r≤n):
  lineX α^(n+1)∣lineX α^r*iter 0 n (tube α β H)↔
  lineX α∣tube α β (iter 0 (n-r) (iter 1 r H)):=by
 obtain⟨B,hB⟩:=rise (α:=α) (β:=β) n r H hr
 rw[hB,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))]
 have hh:IsUnit (n.choose r:Form k):=
  small_unit (Nat.choose_pos hi) ((Nat.choose_le_two_pow n r).trans_lt
   ((Nat.pow_le_pow_right Dp hn).trans_lt Dp))
 constructor
 · intro h
   exact strip_unit hh ((dvd_add_left (dvd_mul_right _ B)).mp h)
 · intro h
   exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)
theorem Sharp.down(hh:Sharp α β H r (n+1))(hr:Raw.index H≤r)(hn:n+1≤14):
  Sharp α β (pd 0 H) r n:=by
 intro a ha
 by_cases h:r≤a
 · have hx:Raw.index (pd 0 H)≤r:=index_lo 0 hr
   apply(at_top hx (by omega) h).mpr
   have h₀:=(at_top hr (show a+1≤14 by omega) (show r≤a+1 by omega)).mp
    (hh (a+1) (by omega))
   rw[show a+1-r=a-r+1 by omega,iter_next] at h₀
   rwa[iter_pd]
 exact dvd_trans (pow_dvd_pow _ (show a+1≤r by omega)) (dvd_mul_right ..)
theorem Sharp.smaller(hh:Sharp α β H r n)(hl:m≤n):Sharp α β H r m:=
 fun a ha=>hh a (ha.trans hl)
end Triple
end Aster71.Contact
end
end TriplePeak
section TripleBack
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
def Back(α:k)(F:Form k)(r n:ℕ):=
 ∀a≤n,lineX α^(a+1)∣lineX α^r*iter 0 a F
variable[CharP k 2130706433]
theorem Back.trim{u:Polynomial k}(hu:IsUnit (cc u))
  (h:Back α (lineX α^q*F+cc u*G) r n)
  (hf:Back α F (r+q) n):Back α G r n:=by
 intro a ha
 have h₀:=h a ha
 rw[iter_plus,iter_factor,show lineX α^q=cc ((localX α)^q) by rw[lineX,map_pow],
  iter_factor,map_pow,←lineX,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc u)] at h₀
 exact strip_unit hu ((dvd_add_right (hf a ha)).mp h₀)
theorem back2_(h:Back α (pd 1 (tube α β (H))) r n)
  (h₀:Back α (tube α β (pd 0 (H))) (r+2) n):
  Back α (tube α β (pd 2 (H))) r n:=by
 have hu:IsUnit (cc (-2)):=by
  rw[map_neg,map_ofNat]
  exact(show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) Dp Dp).neg
 refine Back.trim hu ?_ h₀
 rw[show lineX α^2*(tube α β (pd 0 (H)))+cc (-2)*(tube α β (pd 2 (H))) =
    pd 1 (tube α β (H)) by
  simp only[jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
theorem nb6R(h:Back α (pd 1 (pd 1 (tube α β (H)))) r n)
  (h₀:Back α (pd 1 (tube α β (pd 0 (H)))) (r+2) n):
  Back α (pd 1 (tube α β (pd 2 (H)))) r n:=by
 have hu:IsUnit (cc (-2)):=by
  rw[map_neg,map_ofNat]
  exact(show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) Dp Dp).neg
 refine Back.trim hu ?_ h₀
 rw[show lineX α^2*(pd 1 (tube α β (pd 0 (H))))+cc (-2)*(pd 1 (tube α β (pd 2 (H)))) =
    pd 1 (pd 1 (tube α β (H))) by
  simp only[jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
theorem nf2b(h:Back α (pd 1 (pd 1 (pd 1 (tube α β (H))))) r n)
  (h₀:Back α (pd 1 (pd 1 (tube α β (pd 0 (H))))) (r+2) n):
  Back α (pd 1 (pd 1 (tube α β (pd 2 (H))))) r n:=by
 have hu:IsUnit (cc (-2)):=by
  rw[map_neg,map_ofNat]
  exact(show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) Dp Dp).neg
 refine Back.trim hu ?_ h₀
 rw[show lineX α^2*(pd 1 (pd 1 (tube α β (pd 0 (H)))))+cc (-2)*(pd 1 (pd 1 (tube α β (pd 2 (H))))) =
    pd 1 (pd 1 (pd 1 (tube α β (H)))) by
  simp only[jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
theorem back3_(h:Back α (pd 2 (tube α β (H))) r n)
  (h₀:Back α (tube α β (pd 0 (H))) (r+3) n):
  Back α (tube α β (pd 3 (H))) r n:=by
 have hu:IsUnit (cc (6)):=by
  rw[map_ofNat]
  exact six_unit (cc)
 refine Back.trim hu ?_ h₀
 rw[show lineX α^3*(tube α β (pd 0 (H)))+cc (6)*(tube α β (pd 3 (H))) =
    pd 2 (tube α β (H)) by
  simp only[jet2,map_ofNat,pderiv_mul,map_add,numeral,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
theorem nf2c(h:Back α (pd 1 (pd 2 (tube α β (H)))) r n)
  (h₀:Back α (pd 1 (tube α β (pd 0 (H)))) (r+3) n):
  Back α (pd 1 (tube α β (pd 3 (H)))) r n:=by
 have hu:IsUnit (cc (6)):=by
  rw[map_ofNat]
  exact six_unit (cc)
 refine Back.trim hu ?_ h₀
 rw[show lineX α^3*(pd 1 (tube α β (pd 0 (H))))+cc (6)*(pd 1 (tube α β (pd 3 (H)))) =
    pd 1 (pd 2 (tube α β (H))) by
  simp only[jet2,map_ofNat,pderiv_mul,map_add,numeral,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
end Triple
end Aster71.Contact
end
end TripleBack
section TripleEdge
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem front(h:lineX α^m∣F)(hl:n< m+r):Back α F r n:=
 fun _ hi=>from_order h (lt_of_le_of_lt hi hl)
theorem Back.join{v:Polynomial k}
  (hf:Back α F (r+q) n)(hg:Back α G r n):
  Back α (lineX α^q*F+cc v*G) r n:=by
 intro a ha
 rw[iter_plus,iter_factor,show lineX α^q=cc ((localX α)^q) by rw[lineX,map_pow],
  iter_factor,map_pow,←lineX,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc v)]
 exact dvd_add (hf a ha) (dvd_mul_of_dvd_right (hg a ha) (cc v))
theorem merge2(h₀:Back α (tube α β (pd 0 H)) (r+2) n)
  (h₂:Back α (tube α β (pd 2 H)) r n):
  Back α (pd 1 (tube α β H)) r n:=by
 simpa only[jet1,map_neg,map_ofNat] using Back.join (v:= -2) h₀ h₂
theorem np6N(h₀:Back α (pd 1 (tube α β (pd 0 H))) (r+2) n)
  (h₂:Back α (pd 1 (tube α β (pd 2 H))) r n):
  Back α (pd 1 (pd 1 (tube α β H))) r n:=by
 simpa only[jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,lp,neg_zero,zero_mul,zero_add]
  using Back.join (v:= -2) h₀ h₂
theorem edge(h:lineX α^m∣tube α β H)(hm:n+1≤ m)(hn:n+3≤14)
  (ho:Raw.index H≤6):
  Sharp α β (pd 2 (pd 2 (pd 2 H))) 0 n ∧
  Sharp α β (pd 2 (pd 3 H)) 1 (n+1):=by
 have s111_:Back α (pd 1 (pd 1 (pd 1 (tube α β (H))))) 0 n:=front (r:=0) (n:=n) (partial_local 1 (partial_local 1 (partial_local 1 h))) (by omega)
 have s_:Sharp α β (H) 6 (n+3):=front (r:=6) (n:=(n+3)) h (by omega)
 have s_0:Sharp α β (pd 0 (H)) 6 (n+2):=Sharp.down (n:=(n+2)) (r:=6) s_ ho (by omega)
 have s_00:Sharp α β (pd 0 (pd 0 (H))) 6 (n+1):=Sharp.down (n:=(n+1)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6)) (by omega)
 have s_000:Sharp α β (pd 0 (pd 0 (pd 0 (H)))) 6 n:=Sharp.down (n:=n) (r:=6) s_00 ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6)) (by omega)
 have s1_:Back α (pd 1 (tube α β (H))) 4 (n+2):=front (r:=4) (n:=(n+2)) (partial_local 1 h) (by omega)
 have s_2:Sharp α β (pd 2 (H)) 4 (n+2):=back2_ (r:=4) (n:=(n+2)) s1_ s_0
 have s_02:Sharp α β (pd 0 (pd 2 (H))) 4 (n+1):=Sharp.down (n:=(n+1)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4)) (by omega)
 have s_20:Sharp α β (pd 2 (pd 0 (H))) 4 (n+1):=by rw[pderiv_comm 2 0 (H)];exact s_02
 have s_020:Sharp α β (pd 0 (pd 2 (pd 0 (H)))) 4 n:=Sharp.down (n:=n) (r:=4) s_20 ((index_lo 2 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(2:Coord).val≤4)) (by omega)
 have s_200:Sharp α β (pd 2 (pd 0 (pd 0 (H)))) 4 n:=by rw[pderiv_comm 2 0 (pd 0 (H))];exact s_020
 have s1_00:Back α (pd 1 (tube α β (pd 0 (pd 0 (H))))) 4 n:=merge2 (r:=4) (n:=n) s_000 s_200
 have s_002:Sharp α β (pd 0 (pd 0 (pd 2 (H)))) 4 n:=Sharp.down (n:=n) (r:=4) s_02 ((index_lo 0 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4)) (by omega)
 have s11_:Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+1):=front (r:=2) (n:=(n+1)) (partial_local 1 (partial_local 1 h)) (by omega)
 have s1_0:Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+1):=merge2 (r:=4) (n:=(n+1)) s_00 s_20
 have s1_2:Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+1):=nb6R (r:=2) (n:=(n+1)) s11_ s1_0
 have s_22:Sharp α β (pd 2 (pd 2 (H))) 2 (n+1):=back2_ (r:=2) (n:=(n+1)) s1_2 s_02
 have s_022:Sharp α β (pd 0 (pd 2 (pd 2 (H)))) 2 n:=Sharp.down (n:=n) (r:=2) s_22 ((index_lo 2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2)) (by omega)
 have s_202:Sharp α β (pd 2 (pd 0 (pd 2 (H)))) 2 n:=by rw[pderiv_comm 2 0 (pd 2 (H))];exact s_022
 have s1_02:Back α (pd 1 (tube α β (pd 0 (pd 2 (H))))) 2 n:=merge2 (r:=2) (n:=n) s_002 s_202
 have s1_20:Back α (pd 1 (tube α β (pd 2 (pd 0 (H))))) 2 n:=by rw[pderiv_comm 2 0 (H)];exact s1_02
 have s11_0:Back α (pd 1 (pd 1 (tube α β (pd 0 (H))))) 2 n:=np6N (r:=2) (n:=n) s1_00 s1_20
 have s11_2:Back α (pd 1 (pd 1 (tube α β (pd 2 (H))))) 0 n:=nf2b (r:=0) (n:=n) s111_ s11_0
 have s1_22:Back α (pd 1 (tube α β (pd 2 (pd 2 (H))))) 0 n:=nb6R (r:=0) (n:=n) s11_2 s1_02
 have s_222:Sharp α β (pd 2 (pd 2 (pd 2 (H)))) 0 n:=back2_ (r:=0) (n:=n) s1_22 s_022
 have s12_:Back α (pd 1 (pd 2 (tube α β (H)))) 1 (n+1):=front (r:=1) (n:=(n+1)) (partial_local 1 (partial_local 2 h)) (by omega)
 have s1_3:Back α (pd 1 (tube α β (pd 3 (H)))) 1 (n+1):=nf2c (r:=1) (n:=(n+1)) s12_ s1_0
 have s2_:Back α (pd 2 (tube α β (H))) 3 (n+2):=front (r:=3) (n:=(n+2)) (partial_local 2 h) (by omega)
 have s_3:Sharp α β (pd 3 (H)) 3 (n+2):=back3_ (r:=3) (n:=(n+2)) s2_ s_0
 have s_03:Sharp α β (pd 0 (pd 3 (H))) 3 (n+1):=Sharp.down (n:=(n+1)) (r:=3) s_3 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3)) (by omega)
 have s_23:Sharp α β (pd 2 (pd 3 (H))) 1 (n+1):=back2_ (r:=1) (n:=(n+1)) s1_3 s_03
 exact⟨s_222,s_23⟩
end Triple
end Aster71.Contact
end
end TripleEdge
end
section
set_option Elab.async false
set_option linter.all false
-- TripleKill
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TripleKill
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem three_extract(h:lineX α^m∣tube α β H)(hm:n+1≤ m)(hn:n+3≤14)
  (ho:Raw.index H≤6)(hz:crest H=0):
  lineX α∣tube α β (iter 0 (n+1) (pd 3 (pd 3 H))):=by
 obtain⟨ha,hb⟩:=edge h hm hn ho
 have h₂:Raw.index (pd 2 H)≤4:=index_lo 2 ho
 have h₂₂:Raw.index (pd 2 (pd 2 H))≤2:=index_lo 2 h₂
 have h₂₂₂:Raw.index (pd 2 (pd 2 (pd 2 H)))≤0:=index_lo 2 h₂₂
 have h₃:Raw.index (pd 3 H)≤3:=index_lo 3 ho
 have h₂₃:Raw.index (pd 2 (pd 3 H))≤1:=index_lo 2 h₃
 have ea:lineX α∣tube α β (iter 0 n (pd 2 (pd 2 (pd 2 H)))):=by
  simpa only[Nat.sub_zero,iter_zero] using
   (at_top h₂₂₂ (show n≤14 by omega) (Nat.zero_le n)).mp (ha n le_rfl)
 have eb:lineX α∣tube α β (iter 0 n (pd 1 (pd 2 (pd 3 H)))):=by
  have he:=(at_top h₂₃ (show n+1≤14 by omega) (show 1≤n+1 by omega)).mp (hb _ le_rfl)
  rw[Nat.add_sub_cancel] at he
  exact he
 rw[crest,neg_eq_zero] at hz
 have eq:=congrArg (fun P:Form k=>tube α β (iter 0 n P)) hz
 have hf (p:ℕ) (F:Form k):iter 0 n ((p:Form k)*F)=(p:Form k)*iter 0 n F:=by
  simpa only[map_natCast] using iter_factor 0 n (p:Polynomial k) F
 have hzero:iter 0 n (0:Form k)=0:=by
  simpa only[Nat.cast_zero,zero_mul] using hf 0 H
 rw[iter_plus,iter_plus,←Nat.cast_ofNat (n:=8),←Nat.cast_ofNat (n:=72),
  ←Nat.cast_ofNat (n:=108),hf,hf,hf,hzero,map_add,map_add,map_mul,map_mul,map_mul,
  map_natCast,map_natCast,map_natCast,map_zero] at eq
 rw[iter_next]
 apply strip_unit (small_unit (n:=108) (by decide) (by decide))
 rw[eq_neg_of_add_eq_zero_right eq]
 exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right eb _))
theorem triple_extract(h:lineX α^m∣tube α β H)(hm:n≤m)(hm₃:3≤m)
  (hn:n+2≤14)(ho:Raw.index H≤6)(hz:crest H=0):
  lineX α∣tube α β (iter 0 n (pd 3 (pd 3 H))):=by
 cases n with
 | zero=>
  rw[iter_zero]
  exact dvd_trans (dvd_pow_self _ (show m-1-1≠0 by omega)) (partial_drop (partial_drop h))
 | succ n=>exact three_extract h hm hn ho hz
end Triple
end Aster71.Contact
end
end TripleKill
section TripleLift
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem degree_step(i:Coord)(h:F.totalDegree≤n):
  (pd i F).totalDegree≤n-1:=by
 rw[←weightedTotalDegree_one] at h ⊢
 exact(weightedTotalDegree_pderiv_le_sub 1 i F).trans (Nat.sub_le_sub_right h 1)
theorem erase_positive(hr:Raw.index F≤0)(hd:F.totalDegree≤14)
  (hp:lineX α^m∣pd 0 F):
  lineX α^m∣F-cc (F.coeff 0):=by
 apply line_coeff.mpr
 intro x
 rw[coeff_sub]
 by_cases hx:x=0
 · simp[hx]
 rw[coeff_C,if_neg (Ne.symm hx),sub_zero]
 by_cases he:x∈F.support
 · have hw:Contact.ord x≤0:=le_trans (Finset.le_sup (f:=Finsupp.weight Fin.val) he) hr
   rw[Contact.ord_eq] at hw
   have h₀:0<x 0:=by
    by_contra h
    apply hx
    ext i
    fin_cases i<;>simp<;>omega
   have hm:=(le_degreeOf_of_mem_support 0 he).trans ((degreeOf_le_totalDegree F 0).trans hd)
   obtain⟨y,rfl⟩:=lower_term h₀
   simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hm
   have hu:IsUnit ((y 0:Polynomial k)+1):=by
    have hh:((y 0+1:ℕ):k)≠0:=
     (CharP.cast_eq_zero_iff k 2130706433 (y 0+1)).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simpa only[map_natCast,Nat.cast_add_one,map_add,map_one] using (isUnit_iff_ne_zero.mpr hh).map Polynomial.C
   have hdv:=line_coeff.mp hp y
   rw[coeff_pderiv] at hdv
   obtain⟨a,ha⟩:=hu.exists_right_inv
   have ht:=dvd_mul_of_dvd_left hdv a
   rwa[mul_assoc,ha,mul_one] at ht
 rw[notMem_support_iff.mp he]
 exact dvd_zero _
theorem lift_dvd(hr:Raw.index F≤0)(hd:F.totalDegree≤n)(hn:n≤14)
  (hp:∀j≤n,lineX α^m∣tube α β (iter 0 j F)):lineX α^m∣F:=by
 induction n generalizing F with
 | zero=>
  rw[totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)] at hp ⊢
  have hv:=hp 0 (Nat.zero_le _)
  rw[iter_zero,algHom_C,algebraMap_eq] at hv
  exact hv
 | succ n ih=>
  have hp' (j:ℕ) (hj:j≤n):lineX α^m∣tube α β (iter 0 j (pd 0 F)):=by
   rw[←iter_next]
   exact hp (j+1) (by omega)
  have hr':Raw.index (pd 0 F)≤0:=index_lo 0 hr
  have hd':(pd 0 F).totalDegree≤n:=degree_step 0 hd
  have ht:=ih hr' hd' (by omega) hp'
  have hu:=erase_positive hr (hd.trans hn) ht
  have hv:=carries (tube α β) hu
  rw[map_sub,algHom_C,algebraMap_eq] at hv
  have hc:=(dvd_sub_right (hp 0 (Nat.zero_le _))).mp hv
  exact(dvd_sub_left hc).mp hu
theorem crest_flat(h:lineX α^m∣tube α β H)(hm:n≤m)(hm₃:3≤m)
  (hn:n+2≤14)(ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤n):
  lineX α∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 rw[←pow_one (lineX α)]
 apply lift_dvd (β:=β) hr hd (by omega)
 intro j hj
 rw[pow_one]
 exact triple_extract h (hj.trans hm) hm₃ (by omega) ho hz
end Triple
end Aster71.Contact
end
end TripleLift
end
section
set_option Elab.async false
set_option linter.all false
-- TripleTwice
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TripleTwice
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
def term(α β:k)(H:Form k)(n r:ℕ):=
 (n.choose r:Form k)*tube α β (iter 0 (n-r) (iter 1 r H))
def pair(α β:k)(H:Form k)(n:ℕ):ℕ→Form k
 | 0=>term α β H n 0
 | r+1=>term α β H n (r+1)+lineX α*term α β H n r
theorem term_base:
  term α β (pd 0 H) n 0=term α β H (n+1) 0:=by
 simp only[term,Nat.sub_zero,iter_zero,Nat.choose_zero_right,iter_next 0 n H]
theorem term_step:
  term α β (pd 0 H) n (r+1)+term α β (pd 1 H) n r =
   term α β H (n+1) (r+1):=by
 rw[term,term,term,iter_pd 1 0,←iter_next 0,←iter_next 1 r H,
  Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
 by_cases hl:r<n
 · rw[show n-(r+1)+1=n-r by omega]
   ring
 rw[Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero]
 ring
theorem pair_step:
  pair α β (pd 0 H) n (r+1)+pair α β (pd 1 H) n r =
   pair α β H (n+1) (r+1):=by
 cases r with
 | zero=>rw[pair,pair,pair,←term_step,term_base];ring
 | succ r=>
  rw[pair,pair,pair,←term_step,←term_step]
  ring
theorem iter_null(n:ℕ):iter 0 n (0:Form k)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[iter_more,ih,map_zero]
theorem twice(n r:ℕ)(H:Form k)(ho:Raw.index H≤r):
  ∃B:Form k,lineX α^r*iter 0 n (tube α β H) =
   lineX α^n*(pair α β H n r+lineX α^2*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp[pair,term]⟩
  | succ r=>
   cases r with
   | zero=>exact⟨0,by simp[pair,term]⟩
   | succ r=>
    refine⟨lineX α^r*tube α β H,?_⟩
    simp[pair,term,Nat.choose_eq_zero_of_lt,pow_succ]
    ring
 | succ n ih=>
  have h0:Raw.index (pd 0 H)≤r:=index_lo 0 ho
  rw[iter_jet]
  cases r with
  | zero=>
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho Dp)
   obtain⟨B,hB⟩:=ih 0 _ h0
   refine⟨B,?_⟩
   simp only[h1,map_zero,iter_null,pow_zero,one_mul,add_zero,pair,term_base] at hB ⊢
   rw[hB,pow_succ' (lineX α) n,mul_assoc]
  | succ r=>
   have h1:Raw.index (pd 1 H)≤r:=(index_lo 1 ho).trans (by simp)
   obtain⟨B,hB⟩:=ih (r+1) _ h0
   obtain⟨C',hC⟩:=ih r _ h1
   refine⟨B+C',?_⟩
   rw[mul_add,show lineX α^(r+1)*(lineX α*iter 0 n (tube α β (pd 0 H))) =
    lineX α*(lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
    hB,pow_succ' (lineX α) r,mul_assoc,hC,←pair_step,pow_succ' (lineX α) n]
   ring
end Triple
end Aster71.Contact
end
end TripleTwice
section TripleMatrix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
theorem iter_scalar(i:Coord)(j s:ℕ) [s.AtLeastTwo](P:Form k):
  iter i j (ofNat(s)*P)= ofNat(s)*iter i j P:=by
 rw[←map_ofNat cc,iter_factor]
theorem iter_minus(i:Coord)(j:ℕ)(P:Form k):
  iter i j (-P)= -iter i j P:=by
 induction j with
 | zero=>rfl
 | succ j ih=>rw[iter_more,ih,map_neg,iter_more]
theorem iter_power(i:Coord)(j s:ℕ)(P:Form k):
  iter i j (lineX α^s*P)=lineX α^s*iter i j P:=by
 rw[lineX,←map_pow,iter_factor]
theorem iter_mtwo(i:Coord)(j:ℕ)(P:Form k):
  iter i j ((-2)*P)=(-2)*iter i j P:=by
 simpa only[map_neg,map_ofNat] using iter_factor i j (-2:Polynomial k) P
theorem na01:pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm ..
theorem na1F:pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm ..
theorem na1G:pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm ..
theorem clean_row(h:lineX α^(n+2)∣F)
  (e:F=lineX α^n*(G+lineX α^2*H)):lineX α^2∣G:=by
 rw[e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
 exact(dvd_add_left (dvd_mul_right _ _)).mp h
theorem rowbase(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+0+2≤6+m):lineX α^2 ∣
   1*pair α β (H) n 6:=by
 have hd:lineX α^(n+0+2)∣lineX α^6*iter 0 n (tube α β H):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
 obtain⟨b,e⟩:=twice (α:=α) (β:=β) n 6 (H) ho
 apply clean_row (H:=1*b) hd
 linear_combination 1*lineX α^0*e
theorem row1(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+1+2≤5+m):lineX α^2 ∣
   1*pair α β (pd 0 (H)) n 6+(-2)*pair α β (pd 2 (H)) n 4:=by
 have hd:lineX α^(n+1+2)∣lineX α^5*iter 0 n (pd 1 (tube α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 h))
 obtain⟨b0,e0⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b2,e2⟩:=twice (α:=α) (β:=β) n 4 (pd 2 (H)) ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))
 apply clean_row (H:=1*b0+(-2)*b2) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 1]
 linear_combination 1*lineX α^1*e0+(-2)*lineX α^1*e2
theorem row2(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+1+2≤4+m):lineX α^2 ∣
   1*pair α β (pd 0 (H)) n 6+6*pair α β (pd 3 (H)) n 3:=by
 have hd:lineX α^(n+1+2)∣lineX α^4*iter 0 n (pd 2 (tube α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 h))
 obtain⟨b0,e0⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b3,e3⟩:=twice (α:=α) (β:=β) n 3 (pd 3 (H)) ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3))
 apply clean_row (H:=1*b0+6*b3) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 1]
 linear_combination 1*lineX α^1*e0+6*lineX α^1*e3
theorem row111(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+3+2≤3+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6+(-6)*pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4+12*pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2+(-8)*pair α β (pd 2 (pd 2 (pd 2 (H)))) n 0:=by
 have hd:lineX α^(n+3+2)∣lineX α^3*iter 0 n (pd 1 (pd 1 (pd 1 (tube α β H)))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 1 h))))
 obtain⟨b000,e000⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b002,e002⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b022,e022⟩:=twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(0:Coord).val≤2))
 obtain⟨b222,e222⟩:=twice (α:=α) (β:=β) n 0 (pd 2 (pd 2 (pd 2 (H)))) ((index_lo 2 ((index_lo 2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(2:Coord).val≤0))
 apply clean_row (H:=1*b000+(-6)*b002+12*b022+(-8)*b222) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 3]
 linear_combination 1*lineX α^3*e000+(-6)*lineX α^3*e002+12*lineX α^3*e022+(-8)*lineX α^3*e222
theorem row12(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+2+2≤3+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+6*pair α β (pd 0 (pd 3 (H))) n 3+(-2)*pair α β (pd 0 (pd 2 (H))) n 4+(-12)*pair α β (pd 2 (pd 3 (H))) n 1:=by
 have hd:lineX α^(n+2+2)∣lineX α^3*iter 0 n (pd 1 (pd 2 (tube α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 2 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b03,e03⟩:=twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))
 obtain⟨b02,e02⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b23,e23⟩:=twice (α:=α) (β:=β) n 1 (pd 2 (pd 3 (H))) ((index_lo 2 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(2:Coord).val≤1))
 apply clean_row (H:=1*b00+6*b03+(-2)*b02+(-12)*b23) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 2]
 linear_combination 1*lineX α^2*e00+6*lineX α^2*e03+(-2)*lineX α^2*e02+(-12)*lineX α^2*e23
theorem row3(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+1+2≤3+m):lineX α^2 ∣
   1*pair α β (pd 0 (H)) n 6:=by
 have hd:lineX α^(n+1+2)∣lineX α^3*iter 0 n (pd 3 (tube α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
 obtain⟨b0,e0⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))
 apply clean_row (H:=1*b0) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 1]
 linear_combination 1*lineX α^1*e0
theorem row112(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+3+2≤2+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6+6*pair α β (pd 0 (pd 0 (pd 3 (H)))) n 3+(-4)*pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4+(-24)*pair α β (pd 0 (pd 2 (pd 3 (H)))) n 1+4*pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2:=by
 have hd:lineX α^(n+3+2)∣lineX α^2*iter 0 n (pd 1 (pd 1 (pd 2 (tube α β H)))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 2 h))))
 obtain⟨b000,e000⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b003,e003⟩:=twice (α:=α) (β:=β) n 3 (pd 0 (pd 0 (pd 3 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))
 obtain⟨b002,e002⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 obtain⟨b023,e023⟩:=twice (α:=α) (β:=β) n 1 (pd 0 (pd 2 (pd 3 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(2:Coord).val≤1))).trans (by decide:1-(0:Coord).val≤1))
 obtain⟨b022,e022⟩:=twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(2:Coord).val≤2))).trans (by decide:2-(0:Coord).val≤2))
 apply clean_row (H:=1*b000+6*b003+(-4)*b002+(-24)*b023+4*b022) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 3]
 linear_combination 1*lineX α^3*e000+6*lineX α^3*e003+(-4)*lineX α^3*e002+(-24)*lineX α^3*e023+4*lineX α^3*e022
theorem row22(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+2+2≤2+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+12*pair α β (pd 0 (pd 3 (H))) n 3+36*pair α β (pd 3 (pd 3 (H))) n 0:=by
 have hd:lineX α^(n+2+2)∣lineX α^2*iter 0 n (pd 2 (pd 2 (tube α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 (partial_local 2 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b03,e03⟩:=twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))
 obtain⟨b33,e33⟩:=twice (α:=α) (β:=β) n 0 (pd 3 (pd 3 (H))) ((index_lo 3 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(3:Coord).val≤0))
 apply clean_row (H:=1*b00+12*b03+36*b33) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 2]
 linear_combination 1*lineX α^2*e00+12*lineX α^2*e03+36*lineX α^2*e33
theorem row13(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+2+2≤2+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+(-2)*pair α β (pd 0 (pd 2 (H))) n 4:=by
 have hd:lineX α^(n+2+2)∣lineX α^2*iter 0 n (pd 1 (pd 3 (tube α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 3 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b02,e02⟩:=twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide:6-(2:Coord).val≤4))).trans (by decide:4-(0:Coord).val≤4))
 apply clean_row (H:=1*b00+(-2)*b02) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 2]
 linear_combination 1*lineX α^2*e00+(-2)*lineX α^2*e02
theorem row23(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+2+2≤1+m):lineX α^2 ∣
   1*pair α β (pd 0 (pd 0 (H))) n 6+6*pair α β (pd 0 (pd 3 (H))) n 3:=by
 have hd:lineX α^(n+2+2)∣lineX α^1*iter 0 n (pd 2 (pd 3 (tube α β H))):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 (partial_local 3 h)))
 obtain⟨b00,e00⟩:=twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))).trans (by decide:6-(0:Coord).val≤6))
 obtain⟨b03,e03⟩:=twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3))).trans (by decide:3-(0:Coord).val≤3))
 apply clean_row (H:=1*b00+6*b03) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 2]
 linear_combination 1*lineX α^2*e00+6*lineX α^2*e03
end Triple
end Aster71.Contact
end
end TripleMatrix
end
section
set_option Elab.async false
set_option linter.all false
-- TripleToll
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TripleToll
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem iter_one(i:Coord)(F:Form k):iter i 1 F=pd i F:=rfl
theorem twice8(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:9≤ m)  :
  lineX α^2∣tube α β (iter 0 6 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=8) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=7) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=6) ho h (by omega)
 obtain⟨b23,e23⟩:=row23 (n:=6) ho h (by omega)
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one,show Nat.choose 6 0=1 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
 apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
 rw[Nat.cast_ofNat]
 refine⟨(-3)*b+16*b3+28*b22+(-56)*b23,?_⟩
 linear_combination (-3)*e+16*e3+28*e22+(-56)*e23
theorem twice9(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:9≤ m)(hz:crest H=0):
  lineX α^2∣tube α β (iter 0 7 (pd 3 (pd 3 H))):=by
 obtain⟨b,e⟩:=rowbase (n:=9) ho h (by omega)
 obtain⟨b1,e1⟩:=row1 (n:=8) ho h (by omega)
 obtain⟨b2,e2⟩:=row2 (n:=8) ho h (by omega)
 obtain⟨b111,e111⟩:=row111 (n:=6) ho h (by omega)
 obtain⟨b12,e12⟩:=row12 (n:=7) ho h (by omega)
 obtain⟨b3,e3⟩:=row3 (n:=8) ho h (by omega)
 obtain⟨b112,e112⟩:=row112 (n:=6) ho h (by omega)
 obtain⟨b22,e22⟩:=row22 (n:=7) ho h (by omega)
 obtain⟨b13,e13⟩:=row13 (n:=7) ho h (by omega)
 rw[crest,neg_eq_zero] at hz
 have ecrest:=congrArg (fun P:Form k=>tube α β (iter 0 6 P)) hz
 simp only[iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
  Nat.reduceAdd] at ecrest
 simp only[pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
  iter_one,show Nat.choose 6 1=6 by decide,
  show Nat.choose 6 2=15 by decide,
  show Nat.choose 6 3=20 by decide,
  show Nat.choose 6 4=15 by decide,
  show Nat.choose 6 5=6 by decide,
  show Nat.choose 6 6=1 by decide,
  show Nat.choose 7 1=7 by decide,
  show Nat.choose 7 2=21 by decide,
  show Nat.choose 7 3=35 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 8 2=28 by decide,
  show Nat.choose 8 3=56 by decide,
  show Nat.choose 8 4=70 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
 apply strip_unit (small_unit (n:=6480) (by decide) (by decide))
 rw[Nat.cast_ofNat]
 refine⟨20*b+(-90)*b1+(-135)*b2+84*b111+504*b12+117*b3+(-252)*b112+(-72)*b22+(-216)*b13,?_⟩
 linear_combination 20*e+(-90)*e1+(-135)*e2+84*e111+504*e12+117*e3+(-252)*e112+(-72)*e22+(-216)*e13+84*ecrest
end Triple
end Aster71.Contact
end
end TripleToll
section TripleDouble
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
theorem twice_low(hr:Raw.index F≤0)
  (h:lineX α^m∣tube α β F)(hm:n+2≤m):
  lineX α^2∣tube α β (iter 0 n F):=by
 obtain⟨B,hB⟩:=twice (α:=α) (β:=β) n 0 F hr
 simp only[pow_zero,one_mul,pair,term,Nat.choose_zero_right,Nat.cast_one,
  Nat.sub_zero,iter_zero] at hB
 exact clean_row (dvd_trans (pow_dvd_pow _ hm) (iter_clean _ _ h)) hB
/-- Double vanishing at every point of order at least nine. -/
theorem crest_twice(h:lineX α^m∣tube α β H)(hm:9≤ m)
  (ho:Raw.index H≤6)(hz:crest H=0)
  (hd:(pd 3 (pd 3 H)).totalDegree≤7):
  lineX α^2∣pd 3 (pd 3 H):=by
 have hr:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 refine lift_dvd (β:=β) hr hd (by decide) ?_
 intro j hj
 by_cases hj₁:j=7
 · rw[hj₁]
   exact twice9 ho h hm hz
 by_cases hj₂:j=6
 · rw[hj₂]
   exact twice8 ho h hm
 exact twice_low hr (partial_drop (partial_drop h)) (by omega)
end Triple
end Aster71.Contact
end
end TripleDouble
end
section
set_option Elab.async false
set_option linter.all false
-- TripleCap
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section TripleCap
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
theorem two_rows(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hj:j≤5)(hm:j+5≤ m):
  lineX α^2∣tube α β (iter 0 j (iter 1 6 H)):=by
 obtain⟨B,hB⟩:=rowbase (n:=j+6) ho h (by omega)
 obtain⟨G,hG⟩:=row3 (n:=j+5) ho h (by omega)
 interval_cases j
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
    show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG ⊢
   apply strip_unit (small_unit (n:=1) Dp Dp)
   refine⟨1*B-6*G,?_⟩
   linear_combination 1*hB-6*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
    show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=7) Dp Dp)
   refine⟨2*B-7*G,?_⟩
   linear_combination 2*hB-7*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
    show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=28) Dp Dp)
   refine⟨3*B-8*G,?_⟩
   linear_combination 3*hB-8*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
    show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=84) Dp Dp)
   refine⟨4*B-9*G,?_⟩
   linear_combination 4*hB-9*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
    show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=42) Dp Dp)
   refine⟨1*B-2*G,?_⟩
   linear_combination 1*hB-2*hG
 · simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
    show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
    show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
    Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
   apply strip_unit (small_unit (n:=462) Dp Dp)
   refine⟨6*B-11*G,?_⟩
   linear_combination 6*hB-11*hG
theorem six_shape(ho:Raw.index H≤6)(hs:topSlope H≤n+12):
  Raw.index (iter 1 6 H)≤0∧(iter 1 6 H).totalDegree≤n:=by
 have hw (j:ℕ):
   Raw.index (iter 1 j H)≤6-j∧topSlope (iter 1 j H)≤n+12-2*j:=by
  induction j with
  | zero=>simpa only[iter_zero,mul_zero,Nat.sub_zero] using And.intro ho hs
  | succ j ih=>
   rw[iter_more]
   have he:=(weightedTotalDegree_pderiv_le_sub slope 1 (iter 1 j H)).trans
    (Nat.sub_le_sub_right ih.2 _)
   rw[show slope 1=2 by decide] at he
   constructor
   · exact(index_lo 1 ih.1).trans (by simp;omega)
   · exact he.trans (by omega)
 exact⟨(hw 6).1,(slope_range _).1.trans ((hw 6).2.trans (by omega))⟩
theorem six_coord(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤5)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m):lineX α^2∣iter 1 6 H:=by
 obtain⟨hi,hd⟩:=six_shape ho hs
 exact lift_dvd (β:=β) hi hd (by omega)
  (fun j hj=>two_rows ho h (by omega) (by omega))
end Triple
end Aster71.Contact
end
end TripleCap
section TripleGran
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
theorem iter_coeff_div(i:Coord)(hh:y i+n<2130706433)
  (h:localX α^m∣(iter i n H).coeff y):
  localX α^m∣H.coeff (y+Finsupp.single i n):=by
 induction n generalizing H with
 | zero=>simpa only[iter_zero,Finsupp.single_zero,add_zero] using h
 | succ n ih=>
  rw[iter_next] at h
  have he:=ih (by omega) h
  rw[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,
   ←Finsupp.single_add] at he
  have hu:IsUnit (((y i+n:ℕ):Polynomial k)+1):=by
   have hv:((y i+n+1:ℕ):k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
   simpa only[map_natCast,Nat.cast_add_one,map_add,map_one] using
    (isUnit_iff_ne_zero.mpr hv).map Polynomial.C
  obtain⟨a,ha⟩:=hu.exists_right_inv
  have ht:=dvd_mul_of_dvd_left he a
  rwa[mul_assoc,ha,mul_one] at ht
theorem six_coeff(ho:Raw.index H≤6)(hs:topSlope H≤n+12)(hn:n≤5)
  (h:lineX α^m∣tube α β H)(hm:n+5≤m)(hx:x 1=6):
  localX α^2∣H.coeff x:=by
 have he:=six_coord ho hs hn h hm
 have hx':Finsupp.single (1:Coord) 6≤x:=Finsupp.single_le_iff.mpr hx.ge
 let y:=x-Finsupp.single 1 6
 have hy:y+Finsupp.single 1 6=x:=tsub_add_cancel_of_le hx'
 have h₆:y 1+6<2130706433:=by
  have hv:=congrArg (fun z:Shape=>z 1) hy
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hv
  omega
 exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)
end Triple
end Aster71.Contact
end
end TripleGran
section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]
open Aster71.Bevel
theorem slope_four(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=b)(hu:Raw.index H=6)(hs:b+4≤topSlope H)
  (hl:8≤b)(hr:b≤13)(hm:b≤m+3)(d:ℕ)(hd:d≤262144):
  262144+d*(b-1)≤(∑i,(m-μ i))+altitude d H:=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤b:=(le_totalDegree hx).trans hb.le
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 rw[slope_eq,deg_eq] at hz
 have he':=deg_eq x
 rw[ord_eq] at hw
 by_cases hdeg:b-1≤x.degree
 · exact(Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
    (crest_bound hi hc hp hx ht (by omega:x 0< m) _)
 have hx₁:x 1=6:=by omega
 have ht':topSlope H≤(b-8)+12:=by omega
 let v:=fun i=>if m≤μ i then 2 else if m-1≤μ i then 1 else (0:ℕ)
 have hv:2*262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:2*262144= ∑_i:ι,(2:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split_ifs<;>omega)
 have hh:=roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht (by omega)
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.ceiling d H x hx
 rw[show b-1=x.degree+1 by omega,mul_add,mul_one]
 omega
end Triple
end Aster71.Contact
end
end TripleFour
end
section
set_option Elab.async false
set_option linter.all false
-- SlopeJet
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section SlopeJet
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
def triad(α β:k)(H:Form k)(n:ℕ):ℕ→Form k
 | 0=>term α β H n 0
 | 1=>term α β H n 1+lineX α*term α β H n 0
 | r+2=>term α β H n (r+2)+lineX α*term α β H n (r+1)+lineX α^2*term α β H n r
theorem triad_step:
  triad α β (pd 0 H) n (r+1)+triad α β (pd 1 H) n r =
   triad α β H (n+1) (r+1):=by
 cases r with
 | zero=>rw[triad,triad,triad,←term_step,term_base];ring
 | succ r=>
  cases r with
  | zero=>rw[triad,triad,triad,←term_step,←term_step,term_base];ring
  | succ r=>
   rw[triad,triad,triad,←term_step,←term_step,←term_step]
   ring
theorem thrice(n r:ℕ)(H:Form k)(ho:Raw.index H≤r):
  ∃B:Form k,lineX α^r*iter 0 n (tube α β H) =
   lineX α^n*(triad α β H n r+lineX α^3*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp[triad,term]⟩
  | succ r=>
   cases r with
   | zero=>exact⟨0,by simp[triad,term]⟩
   | succ r=>
    cases r with
    | zero=>exact⟨0,by simp[triad,term]⟩
    | succ r=>
     refine⟨lineX α^r*tube α β H,?_⟩
     simp[triad,term,Nat.choose_eq_zero_of_lt,pow_succ]
     ring
 | succ n ih=>
  have h0:Raw.index (pd 0 H)≤r:=index_lo 0 ho
  rw[iter_jet]
  cases r with
  | zero=>
   have h1:pd 1 H=0:=gone (show Raw.index H<(1:Coord).val by exact lt_of_le_of_lt ho Dp)
   obtain⟨B,hB⟩:=ih 0 _ h0
   refine⟨B,?_⟩
   simp only[h1,map_zero,iter_null,pow_zero,one_mul,add_zero,triad,term_base] at hB ⊢
   rw[hB,pow_succ' (lineX α) n,mul_assoc]
  | succ r=>
   have h1:Raw.index (pd 1 H)≤r:=(index_lo 1 ho).trans (by simp)
   obtain⟨B,hB⟩:=ih (r+1) _ h0
   obtain⟨C',hC⟩:=ih r _ h1
   refine⟨B+C',?_⟩
   rw[mul_add,show lineX α^(r+1)*(lineX α*iter 0 n (tube α β (pd 0 H))) =
    lineX α*(lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
    hB,pow_succ' (lineX α) r,mul_assoc,hC,←triad_step,pow_succ' (lineX α) n]
   ring
theorem wide_clean(h:lineX α^(n+3)∣F)
  (e:F=lineX α^n*(G+lineX α^3*H)):lineX α^3∣G:=by
 rw[e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
 exact(dvd_add_left (dvd_mul_right _ _)).mp h
theorem widebase(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+0+3≤6+m):lineX α^3 ∣
   1*triad α β (H) n 6:=by
 have hd:lineX α^(n+0+3)∣lineX α^6*iter 0 n (tube α β H):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
 obtain⟨b,e⟩:=thrice (α:=α) (β:=β) n 6 (H) ho
 apply wide_clean (H:=1*b) hd
 linear_combination 1*lineX α^0*e
theorem wide3(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hM:n+1+3≤3+m):lineX α^3 ∣
   1*triad α β (pd 0 (H)) n 6:=by
 have hd:lineX α^(n+1+3)∣lineX α^3*iter 0 n (pd 3 (tube α β H)):=by
  apply dvd_trans (pow_dvd_pow _ hM)
  rw[pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
 obtain⟨b0,e0⟩:=thrice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide:6-(0:Coord).val≤6))
 apply wide_clean (H:=1*b0) hd
 simp only[jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
  zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
  na01,na1F,na1G,zero3 2 2 3 ho Dp,map_zero,iter_null]
 rw[pow_add (lineX α) n 1]
 linear_combination 1*lineX α^1*e0
end Triple
end Aster71.Contact
end
end SlopeJet
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
theorem five_double(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:9≤ m)(hz:iter 0 3 (iter 1 6 H)=0):
  lineX α^2∣tube α β (iter 0 4 (iter 1 5 H)):=by
 obtain⟨B,hB⟩:=widebase (n:=9) ho h (by omega)
 obtain⟨G,hG⟩:=wide3 (n:=8) ho h (by omega)
 simp only[triad,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
  show Nat.choose 9 6=84 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 9 4=126 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 4=70 by decide,
  Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
 apply strip_unit (small_unit (n:=126) Dp Dp)
 refine⟨5*B-9*G,?_⟩
 apply mul_left_cancel₀ (lineX_ne α)
 linear_combination 5*hB-9*hG
theorem mixed_double(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:9≤ m)(hz:iter 0 3 (iter 1 6 H)=0):
  lineX α^2∣tube α β (iter 0 4 (iter 1 4 (pd 2 H))):=by
 obtain⟨B,hB⟩:=rowbase (n:=9) ho h (by omega)
 obtain⟨G,hG⟩:=row1 (n:=8) ho h (by omega)
 obtain⟨U,hU⟩:=row13 (n:=7) ho h (by omega)
 simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
  show Nat.choose 9 6=84 by decide,
  show Nat.choose 9 5=126 by decide,
  show Nat.choose 8 6=28 by decide,
  show Nat.choose 8 5=56 by decide,
  show Nat.choose 8 4=70 by decide,
  show Nat.choose 8 3=56 by decide,
  show Nat.choose 7 6=7 by decide,
  show Nat.choose 7 5=21 by decide,
  show Nat.choose 7 4=35 by decide,
  show Nat.choose 7 3=35 by decide,
  Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG hU
 apply strip_unit (small_unit (n:=1260) Dp Dp)
 refine⟨8*B-45*G+72*U,?_⟩
 linear_combination 8*hB-45*hG+72*hU
theorem five_single(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:8≤ m)(hz₀:iter 0 3 (iter 1 6 H)=0)(hj:j≤1):
  lineX α∣tube α β (iter 0 j (iter 0 4 (iter 1 5 H))):=by
 have hz':iter 0 4 (iter 1 6 H)=0:=by rw[iter_more,hz₀,map_zero]
 interval_cases j
 · rw[iter_zero]
   have hz:=hz₀
   obtain⟨B,hB⟩:=rowbase (n:=9) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply strip_unit (small_unit (n:=126) Dp Dp)
   refine⟨B,?_⟩
   apply mul_left_cancel₀ (lineX_ne α)
   linear_combination hB
 · rw[iter_one,←iter_more]
   have hz:=hz'
   obtain⟨B,hB⟩:=rowbase (n:=10) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 10 6=210 by decide,
    show Nat.choose 10 5=252 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply strip_unit (small_unit (n:=252) Dp Dp)
   refine⟨B,?_⟩
   apply mul_left_cancel₀ (lineX_ne α)
   linear_combination hB
theorem mixed_single(ho:Raw.index H≤6)(h:lineX α^m∣tube α β H)
  (hm:8≤ m)(hz₀:iter 0 3 (iter 1 6 H)=0)(hj:j≤1):
  lineX α∣tube α β (iter 0 j (iter 0 4 (iter 1 4 (pd 2 H)))):=by
 have hz':iter 0 4 (iter 1 6 H)=0:=by rw[iter_more,hz₀,map_zero]
 interval_cases j
 · rw[iter_zero]
   have hz:=hz₀
   obtain⟨B,hB⟩:=row1 (n:=8) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 3=56 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply strip_unit (small_unit (n:=140) Dp Dp)
   refine⟨56*tube α β (iter 0 4 (iter 1 5 H)) -
    112*tube α β (iter 0 5 (iter 1 3 (pd 2 H)))-lineX α*B,?_⟩
   linear_combination -hB
 · rw[iter_one,←iter_more]
   have hz:=hz'
   obtain⟨B,hB⟩:=row1 (n:=9) ho h (by omega)
   simp only[pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 4=126 by decide,
    show Nat.choose 9 3=84 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB
   apply strip_unit (small_unit (n:=252) Dp Dp)
   refine⟨126*tube α β (iter 0 5 (iter 1 5 H)) -
    168*tube α β (iter 0 6 (iter 1 3 (pd 2 H)))-lineX α*B,?_⟩
   linear_combination -hB
end Triple
end Aster71.Contact
end
end SlopeRows
-- SlopeShape
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
theorem iter_source(i:Coord)(hn:iter i n F≠0):F≠0:=by
 induction n with
 | zero=>exact hn
 | succ n ih=>
  apply ih
  intro he
  rw[iter_more,he,map_zero] at hn
  exact hn rfl
theorem iter_cost(i:Coord)(hn:iter i n F≠0)(d:ℕ):
  altitude d (iter i n F)+n*d≤altitude d F:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[iter_more] at hn ⊢
  have h:=ih (fun he=>hn (by rw[he,map_zero]))
  rw[Nat.succ_mul]
  have:=partial_height i hn d
  omega
theorem iter_slope(i:Coord)(n:ℕ)(H:Form k):
  topSlope (iter i n H)≤topSlope H-n*Bevel.slope i:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[iter_more,Nat.succ_mul,←Nat.sub_sub]
  exact(weightedTotalDegree_pderiv_le_sub Bevel.slope i _).trans (Nat.sub_le_sub_right ih _)
theorem linear_shape(hs:topSlope F≤1):Raw.index F≤0∧F.totalDegree≤1:=by
 refine⟨?_,(slope_range F).1.trans hs⟩
 apply Finset.sup_le
 intro x hx
 have h:Finsupp.weight Bevel.slope x≤1:=(Finset.le_sup (f:=Finsupp.weight Bevel.slope) hx).trans hs
 change ord x≤0
 rw[ord_eq]
 rw[slope_eq,deg_eq] at h
 omega
theorem nonzero_after(i:Coord)(hh:y i+n<2130706433)
  (h:H.coeff (y+Finsupp.single i n)≠0):
  (iter i n H).coeff y≠0:=by
 induction n generalizing H with
 | zero=>simpa only[iter_zero,Finsupp.single_zero,add_zero] using h
 | succ n ih=>
  rw[iter_next]
  apply ih (by omega)
  rw[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,←Finsupp.single_add]
  apply mul_ne_zero h
  have hv:((y i+n+1:ℕ):k)≠0:=(CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  simpa only[map_natCast,Nat.cast_add_one,map_add,map_one,Polynomial.C_ne_zero] using
   (Polynomial.C_ne_zero.mpr hv)
theorem six_left(hx:x∈H.support)(h₀:x 0=3)(h₁:x 1=6)(h₂:x 2=0)(h₃:x 3=0):
  iter 0 3 (iter 1 6 H)≠0:=by
 have he:x=(0:Shape)+Finsupp.single 0 3+Finsupp.single 1 6:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
 intro hz
 exact hh (by simp[hz])
theorem five_left(hx:x∈H.support)(h₀:x 0=5)(h₁:x 1=5)(h₂:x 2=0)(h₃:x 3=0):
  iter 0 4 (iter 1 5 H)≠0:=by
 have he:x=Finsupp.single 0 1+Finsupp.single 0 4+Finsupp.single 1 5:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
 intro hz
 exact hh (by simp[hz])
theorem mixed_left(hx:x∈H.support)(h₀:x 0=5)(h₁:x 1=4)(h₂:x 2=1)(h₃:x 3=0):
  iter 0 4 (iter 1 4 (pd 2 H))≠0:=by
 have he:x=Finsupp.single 0 1+Finsupp.single 0 4 +
   Finsupp.single 1 4+Finsupp.single 2 1:=by
  ext i;fin_cases i<;>simp[h₀,h₁,h₂,h₃]
 have hn:=mem_support_iff.mp hx
 rw[he] at hn
 have hh:=nonzero_after 0 (by simp) (nonzero_after 1 (by simp) (nonzero_after 2 (by simp) hn))
 rw[iter_one] at hh
 intro hz
 exact hh (by simp[hz])
end Triple
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
theorem to_flat_dvd{α β:k}(hs:topSlope F≤0)
  (h:lineX α^m∣tube α β F):lineX α^m∣F:=by
 have hi:=(linear_shape (show topSlope F≤1 by omega)).1
 have hd:=(slope_range F).1.trans hs
 refine lift_dvd (β:=β) hi hd (by decide) ?_
 intro j hj
 rw[show j=0 by omega,iter_zero]
 exact h
def cut(x:Shape)(H:Form k):=
 iter 0 (x 0) (iter 1 (x 1) (iter 2 (x 2) (iter 3 (x 3) H)))
theorem cut_cost(hn:cut x H≠0)(d:ℕ):
  altitude d (cut x H)+x.degree*d≤altitude d H:=by
 unfold cut at *
 have h₁:=iter_source 0 hn
 have h₂:=iter_source 1 h₁
 have h₃:=iter_source 2 h₂
 have v₀:=iter_cost 0 hn d
 have v₁:=iter_cost 1 h₁ d
 have v₂:=iter_cost 2 h₂ d
 have v₃:=iter_cost 3 h₃ d
 simp only[deg_eq,add_mul]
 omega
theorem step_mem(i:Coord)(n:ℕ)(h:x∈(iter i n H).support):
  x+Finsupp.single i n∈H.support:=by
 induction n generalizing H with
 | zero=>simpa using h
 | succ n ih=>
  rw[iter_next] at h
  have hh:=mem_support_iff.mp (ih h)
  rw[coeff_pderiv,add_assoc,←Finsupp.single_add] at hh
  exact mem_support_iff.mpr (left_ne_zero_of_mul hh)
theorem cut_flat(hu:ord x=6)(hm:∀y∈H.support,ord y=6→y.degree≤x.degree)
  (hi:Raw.index H=6):topSlope (cut x H)≤0:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:ord (y+x)≤6:=(Finset.le_sup (f:=fun z:Shape=>ord z) h).trans hi.le
 have he:ord (y+x)=6:=by
  rw[ord_eq] at hu hl ⊢
  simp only[Finsupp.add_apply] at hl ⊢
  omega
 have hd:=hm _ h he
 rw[map_add Finsupp.degree,deg_eq] at hd
 rw[slope_eq,deg_eq]
 omega
theorem cut_ne(hx:x∈H.support)(hd:x.degree≤16):cut x H≠0:=by
 have hu:x=(0:Shape)+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1) +
   Finsupp.single 2 (x 2)+Finsupp.single 3 (x 3):=by ext i;fin_cases i<;>simp
 have hn:=mem_support_iff.mp hx
 rw[hu] at hn
 rw[deg_eq] at hd
 have he:=nonzero_after 0 (by simp;omega) (nonzero_after 1 (by simp;omega)
  (nonzero_after 2 (by simp;omega) (nonzero_after 3 (by simp;omega) hn)))
 intro h
 unfold cut at h
 rw[h] at he
 exact he rfl
theorem two_zero(ht:Clipped.endWeight H≤1):pd 3 (pd 3 H)=0:=by
 by_contra hz
 obtain⟨x,hx⟩:=support_nonempty.mpr hz
 have h:=step_mem 3 2 (H:=H) (x:=x) hx
 have hl:=(Finset.le_sup (f:=Finsupp.weight Clipped.tag) h).trans ht
 rw[Clipped.tag_eq,Finsupp.add_apply,Finsupp.single_eq_same] at hl
 omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem budget(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
set_option Elab.async false
set_option linter.all false

-- Each item records a mixed partial, a power of lineX and an integer coefficient.
-- Equal monomials are collected before the next differentiation.
-- carry keeps the terms relevant modulo z^m under the stated weight bound.
section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
set_option linter.all false
namespace Aster71.SixCards
structure Key where
 a : ℕ
 b : ℕ
 c : ℕ
 d : ℕ
structure Item where
 k : Key
 exp : ℕ
 val : ℤ
abbrev Tape := List Item
local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
def Key.same (x y : Key) :=
 Nat.beq x.a y.a && Nat.beq x.b y.b && Nat.beq x.c y.c && Nat.beq x.d y.d
def Key.under (x y : Key) :=
 Nat.ble x.a y.a && Nat.ble x.b y.b && Nat.ble x.c y.c && Nat.ble x.d y.d
def Key.mass (x : Key) := x.b +ₙ 2 *ₙ x.c +ₙ 3 *ₙ x.d
def Key.next (i : Fin 4) (k:Key): Key :=
 match i with
 | 0 => {k with a:=k.a +ₙ 1}
 | 1 => {k with b:=k.b +ₙ 1}
 | 2 => {k with c:=k.c +ₙ 1}
 | 3 => {k with d:=k.d +ₙ 1}
def insert (x : Item) : Tape → Tape
 | []=>[x]
 | y::ys=>bif Nat.beq x.exp y.exp && x.k.same y.k then
      {x with val:=Int.add x.val y.val}::ys
   else y::insert x ys
def push (x : Item) : Tape → Tape
 | []=>[x]
 | y::ys=>bif Nat.beq x.exp y.exp && x.k.same y.k then
      {x with val:=Int.add x.val y.val}::ys
   else x::y::ys
def pair (i : Fin 4) (x : Item) (xs:Tape) :=
 let ys:=push ⟨x.k.next 0,x.exp +ₙ (i.val +ₙ 1), x.val⟩ xs
 match i with
 | 0=>push ⟨x.k.next 1,x.exp,x.val⟩ ys
 | 1=>push ⟨x.k.next 2,x.exp,Int.mul (-2) x.val⟩ ys
 | 2=>push ⟨x.k.next 3,x.exp,Int.mul 6 x.val⟩ ys
 | 3=>ys
def one (i : Fin 4) : Tape → Tape
 | []=>[]
 | y::ys=>pair i y (one i ys)
def many (i:Fin 4): ℕ→Tape→Tape
 | 0,xs=>xs
 | n+1,xs=>one i (many i n xs)
def expose (x:Item) :=
 many 0 x.k.a (many 1 x.k.b (many 2 x.k.c (many 3 x.k.d [⟨⟨0,0,0,0⟩,x.exp,x.val⟩])))
def carry (m n:ℕ)(kills:List Key)(xs:Tape) : Tape→Tape
 | []=>xs
 | y::ys=> let rs:=carry m n kills xs ys
           bif Nat.ble m y.exp || Nat.ble (n +ₙ 1) y.k.mass || kills.any (fun p=>p.under y.k)
           then rs else insert y rs
def expand (m n:ℕ)(kills:List Key) : Tape → Tape → Tape
 | [],target=>target
 | y::ys,target=>carry m n kills (expand m n kills ys target) (expose y)
def test (m n:ℕ)(kills:List Key)(rows target : Tape) := (expand m n kills rows target).all (fun x=>decide (x.val=0))
end Aster71.SixCards

namespace Aster71.SixCards
noncomputable section

structure Frame (R:Type) [CommRing R] where
 z : R
 T : R →+* R
 p : Fin 4 → R →+ R
 wt : R→ℕ
 price : ∀ (i:Fin 4) F, p i F ≠ 0 → wt (p i F) + i.val ≤ wt F
 flip : ∀ i j F, p i (p j F) = p j (p i F)
 keep : ∀ i (n:ℕ) (v:ℤ) F, p i (v*z^n*F) = v*z^n*p i F
 dvd : ∀ i (n:ℕ) F, z^n ∣ F → z^n ∣ p i F
 jet0 : ∀ F, p 0 (T F) = z^1*T (p 0 F) + T (p 1 F)
 jet1 : ∀ F, p 1 (T F) = z^2*T (p 0 F) + (-2)*T (p 2 F)
 jet2 : ∀ F, p 2 (T F) = z^3*T (p 0 F) + 6*T (p 3 F)
 jet3 : ∀ F, p 3 (T F) = z^4*T (p 0 F)

namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) {H:R} {m n:ℕ}

def rep (i:Fin 4) : ℕ→R→R
 | 0,F=>F
 | a+1,F=>f.p i (rep i a F)

def act (k:Key) (F:R) : R :=
 f.rep 0 k.a (f.rep 1 k.b (f.rep 2 k.c (f.rep 3 k.d F)))

theorem rep_zero (i:Fin 4) (a:ℕ) : f.rep i a 0=0:=by
 induction a with
 | zero=>rfl
 | succ a ih=>rw[rep,ih,map_zero]

theorem rep_dvd (i:Fin 4) (a:ℕ) (h:f.z^m ∣ H) : f.z^m ∣ f.rep i a H:=by
 induction a with
 | zero=>exact h
 | succ a ih=>exact f.dvd i m _ ih

theorem rep_flip (i j:Fin 4) (a:ℕ) (F:R) :
 f.p i (f.rep j a F) = f.rep j a (f.p i F):=by
 induction a with
 | zero=>rfl
 | succ a ih=>rw[rep,rep,f.flip,ih]

theorem act_next (i:Fin 4) (k:Key) (F:R) :
 f.act (k.next i) F=f.p i (f.act k F):=by
 fin_cases i
 · rfl
 · unfold act
   rw[f.rep_flip]
   rfl
 · unfold act
   rw[f.rep_flip,f.rep_flip]
   rfl
 · unfold act
   rw[f.rep_flip,f.rep_flip,f.rep_flip]
   rfl

theorem rep_rev (i:Fin 4) (a:ℕ) {F:R} (h:f.rep i a F ≠ 0) :
 F ≠ 0 ∧ f.wt (f.rep i a F) + a*i.val ≤ f.wt F:=by
 induction a with
 | zero=>exact ⟨h,by simp[rep]⟩
 | succ a ih=>
   rw[rep] at h ⊢
   have h' := f.price i _ h
   have he : f.rep i a F ≠ 0 := fun h''=>h (by rw[h'',map_zero])
   obtain ⟨h₁,h₂⟩:=ih he
   refine ⟨h₁,?_⟩
   rw[add_mul,one_mul]
   omega

theorem too_high (hw:f.wt H ≤ n) (k:Key) (hk:n < k.mass) : f.act k H=0:=by
 by_contra he
 unfold act at he
 obtain ⟨ha,ga⟩:= f.rep_rev _ _ he
 obtain ⟨hb,gb⟩:= f.rep_rev _ _ ha
 obtain ⟨hc,gc⟩:= f.rep_rev _ _ hb
 obtain ⟨hd,gd⟩:= f.rep_rev _ _ hc
 change n<k.b+2*k.c+3*k.d at hk
 simp only [Fin.val_zero, Fin.val_one, show ((2:Fin 4).val)=2 from rfl,
   show ((3:Fin 4).val)=3 from rfl] at ga gb gc gd
 omega

theorem beyond {x y:Key} (h:x.under y=true) (hx:f.act x H=0) : f.act y H=0:=by
 rcases x with ⟨a,b,c,d⟩
 rcases y with ⟨i,j,l,r⟩
 simp only [Key.under,Bool.and_eq_true,Nat.ble_eq] at h
 rcases h with ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
 induction i,ha using Nat.le_induction with
 | succ i _ ih=>exact (f.act_next 0 ⟨i,j,l,r⟩ H).trans (by rw[ih,map_zero])
 | base=>
   induction j,hb using Nat.le_induction with
   | succ j _ ih=>exact (f.act_next 1 ⟨a,j,l,r⟩ H).trans (by rw[ih,map_zero])
   | base=>
     induction l,hc using Nat.le_induction with
     | succ l _ ih=>exact (f.act_next 2 ⟨a,b,l,r⟩ H).trans (by rw[ih,map_zero])
     | base=>
       induction r,hd using Nat.le_induction with
       | succ r _ ih=>exact (f.act_next 3 ⟨a,b,c,r⟩ H).trans (by rw[ih,map_zero])
       | base=>exact hx

end Frame
end
end Aster71.SixCards

namespace Aster71.SixCards
noncomputable section

theorem Key.same_eq {x y:Key} (h:x.same y=true):x=y:=by
 cases x; cases y
 simp only [Key.same,Bool.and_eq_true,Nat.beq_eq] at h
 rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
 rfl

namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) (H:R)

def atom (x:Item):R := x.val*f.z^x.exp*f.T (f.act x.k H)

def sumRows : Tape→R
 | []=>0
 | y::ys=> f.atom H y + sumRows ys

theorem addOne (x:Item) (ys:Tape) :
 f.sumRows H (insert x ys)=f.atom H x+f.sumRows H ys:=by
 induction ys with
 | nil=>rfl
 | cons y ys ih=>
   rw[insert]
   by_cases h:(Nat.beq x.exp y.exp && x.k.same y.k)=true
   · rw[h]
     rcases Bool.and_eq_true _ _ |>.mp h with ⟨ha,hb⟩
     have ha':= Nat.beq_eq.mp ha
     have hb':= Key.same_eq hb
     simp only [cond_true,sumRows,atom,ha',hb',show Int.add x.val y.val = x.val + y.val from rfl,Int.cast_add]
     ring
   · rw[Bool.eq_false_iff.mpr h]
     change f.atom H y+f.sumRows H (insert x ys)=_
     rw[ih,sumRows,add_left_comm]

theorem addPush (x:Item) (ys:Tape) :
 f.sumRows H (push x ys)=f.atom H x+f.sumRows H ys:=by
 cases ys with
 | nil=>rfl
 | cons y ys=>
   rw[push]
   by_cases h:(Nat.beq x.exp y.exp && x.k.same y.k)=true
   · rw[h]
     rcases Bool.and_eq_true _ _ |>.mp h with ⟨ha,hb⟩
     have ha':= Nat.beq_eq.mp ha
     have hb':= Key.same_eq hb
     simp only [cond_true,sumRows,atom,ha',hb',show Int.add x.val y.val = x.val + y.val from rfl,Int.cast_add]
     ring
   · rw[Bool.eq_false_iff.mpr h]
     rfl

theorem addPair (i:Fin 4) (x:Item) (ys:Tape):
 f.sumRows H (pair i x ys)=f.p i (f.atom H x)+f.sumRows H ys:=by
 unfold atom
 rw[f.keep]
 fin_cases i
 · change f.sumRows H (push ⟨x.k.next 1,x.exp,x.val⟩
     (push ⟨x.k.next 0,x.exp+1,x.val⟩ ys))=x.val*f.z^x.exp*f.p 0 (f.T (f.act x.k H))+f.sumRows H ys
   rw[f.addPush,f.addPush,f.jet0]
   simp only[atom,act_next,pow_add]
   ring
 · change f.sumRows H (push ⟨x.k.next 2,x.exp,(-2)*x.val⟩
     (push ⟨x.k.next 0,x.exp+2,x.val⟩ ys))=x.val*f.z^x.exp*f.p 1 (f.T (f.act x.k H))+f.sumRows H ys
   rw[f.addPush,f.addPush,f.jet1]
   simp only[atom,act_next,pow_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
   ring
 · change f.sumRows H (push ⟨x.k.next 3,x.exp,6*x.val⟩
     (push ⟨x.k.next 0,x.exp+3,x.val⟩ ys))=x.val*f.z^x.exp*f.p 2 (f.T (f.act x.k H))+f.sumRows H ys
   rw[f.addPush,f.addPush,f.jet2]
   simp only[atom,act_next,pow_add,Int.cast_mul,Int.cast_ofNat]
   ring
 · change f.sumRows H (push ⟨x.k.next 0,x.exp+4,x.val⟩ ys)=x.val*f.z^x.exp*f.p 3 (f.T (f.act x.k H))+f.sumRows H ys
   rw[f.addPush,f.jet3]
   simp only[atom,act_next,pow_add]
   ring

theorem nextRow (i:Fin 4) (xs:Tape) :
 f.sumRows H (one i xs)=f.p i (f.sumRows H xs):=by
 induction xs with
 | nil=>exact (map_zero (f.p i)).symm
 | cons x xs ih=>rw[one,addPair,ih,sumRows,map_add]

theorem manyRows (i:Fin 4) (u:ℕ) (xs:Tape) :
 f.sumRows H (many i u xs)=f.rep i u (f.sumRows H xs):=by
 induction u with
 | zero=>rfl
 | succ u ih=>rw[many,nextRow,ih,rep]

theorem row_dvd {m:ℕ} (x:Item) (h:f.z^m ∣ f.T H) :
 f.z^m ∣ f.sumRows H (expose x):=by
 unfold expose
 rw[f.manyRows,f.manyRows,f.manyRows,f.manyRows]
 apply f.rep_dvd; apply f.rep_dvd; apply f.rep_dvd; apply f.rep_dvd
 rw[sumRows,sumRows,add_zero]
 exact dvd_mul_of_dvd_right h _

end Frame
end
end Aster71.SixCards

namespace Aster71.SixCards
noncomputable section
namespace Frame
variable {R:Type} [CommRing R] (f:Frame R) {H:R} {m l n:ℕ} {ks:List Key}

def kills (H:R) : List Key → Prop
 | []=>True
 | k::xs=>f.act k H=0 ∧ kills H xs

theorem applies (hc:f.kills H ks) (y:Key) (h:ks.any (fun q=>q.under y)=true):
    f.act y H=0:=by
 induction ks with
 | nil=>contradiction
 | cons x ks ih=>
   rw[kills] at hc
   rw[List.any_cons,Bool.or_eq_true] at h
   exact h.elim (fun hl=>f.beyond hl hc.1) (ih hc.2)

theorem discarded (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
    (x:Item) (h:Nat.ble m x.exp || Nat.ble (Nat.add n 1) x.k.mass ||
      ks.any (fun q=>q.under x.k) = true) :
    f.z^l ∣ f.atom H x:=by
 simp only [Bool.or_eq_true,Nat.ble_eq] at h
 rcases h with (h|h)|h
 · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow f.z (hl.trans h)) _) _
 · rw[atom,f.too_high hw x.k h,map_zero,mul_zero]
   exact dvd_zero _
 · rw[atom,f.applies hc x.k h,map_zero,mul_zero]
   exact dvd_zero _

theorem carry_dvd (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks) (xs ys:Tape):
 f.z^l ∣ f.sumRows H ys+f.sumRows H xs-f.sumRows H (carry m n ks xs ys):=by
 induction ys with
 | nil=>simp [sumRows,carry]
 | cons y ys ih=>
   rw[carry,sumRows]
   by_cases h:(Nat.ble m y.exp || Nat.ble (Nat.add n 1) y.k.mass ||
       ks.any (fun q=>q.under y.k)) = true
   · rw[h,cond_true,add_assoc,add_sub_assoc]
     exact dvd_add (f.discarded hl hw hc y h) ih
   · rw[Bool.eq_false_iff.mpr h,cond_false,f.addOne,add_assoc,add_sub_add_left_eq_sub]
     exact ih

theorem check_dvd (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
 (h:f.z^l ∣ f.T H) (xs ys:Tape)
 (he:f.z^l ∣ f.sumRows H (expand m n ks xs ys)) : f.z^l ∣ f.sumRows H ys:=by
 induction xs with
 | nil=>exact he
 | cons x xs ih=>
   rw[expand] at he
   have hm:=dvd_add (f.carry_dvd hl hw hc (expand m n ks xs ys) (expose x)) he
   rw[sub_add_cancel] at hm
   exact ih ((dvd_add_right (f.row_dvd H x h)).mp hm)

theorem all_zero (xs:Tape) (hh:xs.all (fun x=>decide (x.val=0))=true) :
 f.sumRows H xs=0:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   rw[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hh
   rw[sumRows,ih hh.2,atom,hh.1]
   simp

theorem verify (hl:l≤m) (hw:f.wt H ≤ n) (hc:f.kills H ks)
 (h:f.z^l ∣ f.T H) (xs ys:Tape) (he:test m n ks xs ys=true) : f.z^l ∣ f.sumRows H ys:=by
 apply f.check_dvd hl hw hc h xs ys
 rw[f.all_zero _ he]
 exact dvd_zero _

end Frame
end
end Aster71.SixCards

noncomputable section
namespace Aster71.Contact.Triple.LineEight
open MvPolynomial
variable {k:Type} [Field k]
def sixArray (α β:k):Aster71.SixCards.Frame (Form k) where
 z:=lineX α
 T:=(tube α β).toRingHom
 p:=fun i=> (pderiv (R:=Polynomial k) i).toLinearMap.toAddMonoidHom
 wt:=Raw.index
 price:=by
   intro i F hn
   change pderiv i F ≠ 0 at hn
   have hl:i.val ≤ weightedTotalDegree Fin.val F := le_of_not_gt (fun h=>hn (gone h))
   change weightedTotalDegree Fin.val (pderiv i F)+i.val ≤ weightedTotalDegree Fin.val F
   exact (Nat.add_le_add_right (weightedTotalDegree_pderiv_le_sub Fin.val i F) i.val).trans_eq
     (Nat.sub_add_cancel hl)
 flip:=pderiv_comm
 keep:=by
   intro i n v F
   change pderiv i ((v:Form k)*lineX α^n*F)=(v:Form k)*lineX α^n*pderiv i F
   rw[lineX,←map_pow,←map_intCast (MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)),
      ←map_mul,pderiv_C_mul]
 dvd:=fun i _ _ h=>partial_local i h
 jet0:=jet0
 jet1:=jet1
 jet2:=jet2
 jet3:=jet3

end Aster71.Contact.Triple.LineEight
end

end

noncomputable section
namespace Aster71.Contact.Triple.LineEight
open MvPolynomial Aster71.SixCards
variable {k:Type} [Field k] {H:Form k} {m:ℕ}

-- A mixed partial, in the same order as the four iterated pderiv operators.
def sixTouch (g:Key) (H:Form k):Form k :=
 iter 0 g.a (iter 1 g.b (iter 2 g.c (iter 3 g.d H)))

def sixInactive (H:Form k) : List Key→Prop
 | []=> True
 | k::ks=>sixTouch k H=0 ∧ sixInactive H ks

private theorem sixPower_eq (α β:k) (i:Fin 4) (n:ℕ) (F:Form k) :
  (sixArray α β).rep i n F=iter i n F:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Frame.rep,ih,iter_more];rfl

private theorem sixTouch_eq (α β:k) (g:Key) (F:Form k):
 (sixArray α β).act g F=sixTouch g F:=by
 simp only [Frame.act,sixTouch,sixPower_eq]

private theorem sixInactive_eq (α β:k) (gs:List Key) (h:sixInactive H gs):
 (sixArray α β).kills H gs:=by
 induction gs with
 | nil=>exact True.intro
 | cons g gs ih=>rw[Frame.kills,sixTouch_eq];exact ⟨h.1,ih h.2⟩

-- Low to high: the four multiplicities (5,5,3,3 bits), exponent (5), sign (1),
-- and absolute value. No bounds on this encoding enter the proof.
def sixItemof (w:ℕ) : Item :=
 let c:=Nat.div w 4194304
 ⟨⟨Nat.mod w 32,Nat.mod (Nat.div w 32) 32,Nat.mod (Nat.div w 1024) 8,
     Nat.mod (Nat.div w 8192) 8⟩,Nat.mod (Nat.div w 65536) 32,
     bif Nat.beq (Nat.mod (Nat.div w 2097152) 2) 0 then (c:ℤ) else -(c:ℤ)⟩

def sixGridok (ks:List Key) (n e u:ℕ) (q:Key) (xs:List ℕ) : Bool :=
 decide (0 < u ∧ u < 2130706433) && test n 6 ks (xs.map sixItemof) [⟨q,e,-(u:ℤ)⟩]

private theorem sixSwitchsign {R:Type} [CommRing R] {x y z:R} {u:ℕ}
 (h:x ∣ -(u:R)*y*z):x ∣ (u:R)*(y*z):=by
 rw[neg_mul,neg_mul,mul_assoc] at h
 exact dvd_neg.mp h

theorem sixEarned [CharP k 2130706433] (α β:k) (hi:Raw.index H ≤ 6)
 (h:lineX α^m ∣ tube α β H) (ks:List Key) (hc:sixInactive H ks)
 (n e u:ℕ) (q:Key) (xs:List ℕ) (hp:sixGridok ks n e u q xs=true):
 lineX α^(min m n-e) ∣ tube α β (sixTouch q H):=by
 rw[sixGridok,Bool.and_eq_true,decide_eq_true_eq] at hp
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m n)) h
 apply cancel_line (m:=min m n) (w:=e)
 apply strip_unit (small_unit hp.1.1 hp.1.2)
 have hv:=(sixArray α β).verify (H:=H) (min_le_right m n) hi
   (sixInactive_eq α β ks hc) h₀ (xs.map sixItemof) [⟨q,e,-(u:ℤ)⟩] hp.2
 rw[Frame.sumRows,Frame.sumRows,add_zero,Frame.atom,sixTouch_eq,Int.cast_neg,
   Int.cast_natCast] at hv
 exact sixSwitchsign hv

end Aster71.Contact.Triple.LineEight
end
end
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LowRows
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11112" x:max => pd 1 (D1112 x)

theorem no2B (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (D222 H) :=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 8 ⟨0,0,3,0⟩
  [6553696,12722240,14696480] (by decide+kernel)

theorem no2A (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-4) ∣ T (D123 H) :=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 4 24 ⟨0,1,1,1⟩
  [10748961,8593441,8528897,10567681,8463392,10502176,6301696] (by decide+kernel)

theorem no2z (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D11112 H) :=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 10 ⟨0,4,1,0⟩
  [23396388,21176324,42205251,44056579,44236898,125961282,128000066,253823010,251667490,41946114,21102721,6357152] (by decide+kernel)

theorem nc9O (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D01122 H) :=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 24 ⟨1,2,2,0⟩
  [25428035,52568099,25182211,35848290,52560962,100737090,100730914,102769698,18877442,12714113,18882657] (by decide+kernel)

theorem nc9M (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D00222 H) :=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 8 ⟨2,0,3,0⟩
  [6488162,12715074,14747682,4197378] (by decide+kernel)

theorem nc9N (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D01113 H) :=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 120 ⟨1,3,0,1⟩
  [21234692,23273476,128188483,251797539,127942659,251854946,251790402,631316546,757139490,754983970,125832194,190972033,167838817,83894369,50397344,65012864] (by decide+kernel)

theorem nc9L (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 10-5) ∣ T (D00123 H) :=
 LineEight.sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 10 5 240 ⟨2,1,1,1⟩
  [23331844,21176324,44302403,84025379,83960835,127942659,84082786,84018242,211886146,337709090,335553570,41946114,65142913,83952737,16842912,23069824] (by decide+kernel)

end LowRows
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
set_option Elab.async false
set_option linter.all false
namespace Aster71.CardCases19
theorem pick6 (a b c : ℕ) (h : a+2*b+3*c=6) (h₃ : c ≤ 1) :
    (a=0 ∧ b=3 ∧ c=0) ∨
    (a=1 ∧ b=1 ∧ c=1) ∨
    (a=2 ∧ b=2 ∧ c=0) ∨
    (a=3 ∧ b=0 ∧ c=1) ∨
    (a=4 ∧ b=1 ∧ c=0) ∨
    (a=6 ∧ b=0 ∧ c=0) := by
  have table : ∀ (a : Fin 7) (b : Fin 4) (c : Fin 2), a.val+2*b.val+3*c.val=6 →
    (a.val=0 ∧ b.val=3 ∧ c.val=0) ∨
    (a.val=1 ∧ b.val=1 ∧ c.val=1) ∨
    (a.val=2 ∧ b.val=2 ∧ c.val=0) ∨
    (a.val=3 ∧ b.val=0 ∧ c.val=1) ∨
    (a.val=4 ∧ b.val=1 ∧ c.val=0) ∨
    (a.val=6 ∧ b.val=0 ∧ c.val=0) := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h

theorem pick7 (a b c : ℕ) (h : a+2*b+3*c=7) :
    (a=0 ∧ b=2 ∧ c=1) ∨
    (a=1 ∧ b=0 ∧ c=2) ∨
    (a=1 ∧ b=3 ∧ c=0) ∨
    (a=2 ∧ b=1 ∧ c=1) ∨
    (a=3 ∧ b=2 ∧ c=0) ∨
    (a=4 ∧ b=0 ∧ c=1) ∨
    (a=5 ∧ b=1 ∧ c=0) ∨
    (a=7 ∧ b=0 ∧ c=0) := by
  have table : ∀ (a : Fin 8) (b : Fin 4) (c : Fin 3), a.val+2*b.val+3*c.val=7 →
    (a.val=0 ∧ b.val=2 ∧ c.val=1) ∨
    (a.val=1 ∧ b.val=0 ∧ c.val=2) ∨
    (a.val=1 ∧ b.val=3 ∧ c.val=0) ∨
    (a.val=2 ∧ b.val=1 ∧ c.val=1) ∨
    (a.val=3 ∧ b.val=2 ∧ c.val=0) ∨
    (a.val=4 ∧ b.val=0 ∧ c.val=1) ∨
    (a.val=5 ∧ b.val=1 ∧ c.val=0) ∨
    (a.val=7 ∧ b.val=0 ∧ c.val=0) := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h

end Aster71.CardCases19
end
section
set_option Elab.async false
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
local notation "D1" x:max => pd 1 x
local notation "D2" x:max => pd 2 x
local notation "D3" x:max => pd 3 x
local notation "D11" x:max => pd 1 (D1 x)
local notation "D12" x:max => pd 1 (D2 x)
local notation "D13" x:max => pd 1 (D3 x)
local notation "D22" x:max => pd 2 (D2 x)
local notation "D23" x:max => pd 2 (D3 x)
local notation "D111" x:max => pd 1 (D11 x)
local notation "D112" x:max => pd 1 (D12 x)
local notation "D113" x:max => pd 1 (D13 x)
local notation "D122" x:max => pd 1 (D22 x)
local notation "D123" x:max => pd 1 (D23 x)
local notation "D222" x:max => pd 2 (D22 x)
local notation "D0123" x:max => pd 0 (D123 x)
local notation "D0222" x:max => pd 0 (D222 x)
local notation "D1111" x:max => pd 1 (D111 x)
local notation "D1112" x:max => pd 1 (D112 x)
local notation "D1113" x:max => pd 1 (D113 x)
local notation "D1122" x:max => pd 1 (D122 x)
local notation "D00123" x:max => pd 0 (D0123 x)
local notation "D00222" x:max => pd 0 (D0222 x)
local notation "D01113" x:max => pd 0 (D1113 x)
local notation "D01122" x:max => pd 0 (D1122 x)
local notation "D11111" x:max => pd 1 (D1111 x)
local notation "D11112" x:max => pd 1 (D1112 x)
local notation "D000123" x:max => pd 0 (D00123 x)
local notation "D000222" x:max => pd 0 (D00222 x)
local notation "D001113" x:max => pd 0 (D01113 x)
local notation "D001122" x:max => pd 0 (D01122 x)
local notation "D011112" x:max => pd 0 (D11112 x)
local notation "D111111" x:max => pd 1 (D11111 x)
local notation "D0000123" x:max => pd 0 (D000123 x)
local notation "D0000222" x:max => pd 0 (D000222 x)
local notation "D0001113" x:max => pd 0 (D001113 x)
local notation "D0001122" x:max => pd 0 (D001122 x)
local notation "D0011112" x:max => pd 0 (D011112 x)
local notation "D0111111" x:max => pd 0 (D111111 x)
local notation "D00000123" x:max => pd 0 (D0000123 x)
local notation "D00000222" x:max => pd 0 (D0000222 x)
local notation "D00001113" x:max => pd 0 (D0001113 x)
local notation "D00001122" x:max => pd 0 (D0001122 x)
local notation "D00011112" x:max => pd 0 (D0011112 x)
local notation "D00111111" x:max => pd 0 (D0111111 x)
local notation "D000000123" x:max => pd 0 (D00000123 x)
local notation "D000000222" x:max => pd 0 (D00000222 x)
local notation "D000001113" x:max => pd 0 (D00001113 x)
local notation "D000001122" x:max => pd 0 (D00001122 x)
local notation "D000011112" x:max => pd 0 (D00011112 x)
local notation "D000111111" x:max => pd 0 (D00111111 x)
local notation "D0000000123" x:max => pd 0 (D000000123 x)
local notation "D0000000222" x:max => pd 0 (D000000222 x)
local notation "D0000001113" x:max => pd 0 (D000001113 x)
local notation "D0000001122" x:max => pd 0 (D000001122 x)
local notation "D0000011112" x:max => pd 0 (D000011112 x)
local notation "D0000111111" x:max => pd 0 (D000111111 x)
local notation "D00000000123" x:max => pd 0 (D0000000123 x)
local notation "D00000000222" x:max => pd 0 (D0000000222 x)
local notation "D00000001113" x:max => pd 0 (D0000001113 x)
local notation "D00000001122" x:max => pd 0 (D0000001122 x)
local notation "D00000011112" x:max => pd 0 (D0000011112 x)
local notation "D00000111111" x:max => pd 0 (D0000111111 x)

theorem nc8b (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-3) ∣ T (D222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 3 8 ⟨0,0,3,0⟩
  [12656704,6488160] (by decide+kernel)

theorem nc8a (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-3) ∣ T (D123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 3 36 ⟨0,1,1,1⟩
  [6294528,12592160,12657665,12722209,14877729] (by decide+kernel)

theorem nc79 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D1122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 24 ⟨0,2,2,0⟩
  [16785504,6422656,52502593,52568098,25428034] (by decide+kernel)

theorem nc75 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D0222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 16 ⟨1,0,3,0⟩
  [8396896,6422656] (by decide+kernel)

theorem nc78 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D1113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 6 ⟨0,3,0,1⟩
  [14754818,4197377,4457475] (by decide+kernel)

theorem nc74 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D0123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 36 ⟨1,1,1,1⟩
  [6299744,4197377,14689313,4260960] (by decide+kernel)

theorem nc77 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D11112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 10 ⟨0,4,1,0⟩
  [21110788,6291616,21037185,23330852,44171362,42139715] (by decide+kernel)

theorem ncg5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D01122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 120 ⟨1,2,2,0⟩
  [8388768,86056995,23134337,42139715] (by decide+kernel)

theorem ncg3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D00222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 80 ⟨2,0,3,0⟩
  [6291616,86056995,125837378,21037185,86114402,42139715] (by decide+kernel)

theorem ncg4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D01113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 180 ⟨1,3,0,1⟩
  [107094020,10485920,169878531,44113955,125837378,62980225,105055236,128057442,84082755,44041313,128058403,125831202] (by decide+kernel)

theorem ncg2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-4) ∣ T (D00123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 4 432 ⟨2,1,1,1⟩
  [8527876,4194464,83895299,134291491,102768706,39911553,10683396,75628642,44236867,33555553,52560931,27265058] (by decide+kernel)

theorem nc76 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 1 ⟨0,6,0,0⟩
  [27402245,4521990] (by decide+kernel)

theorem nc73 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 10 ⟨1,4,1,0⟩
  [8527877,21045284,10747941] (by decide+kernel)

theorem nc71 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 120 ⟨2,2,2,0⟩
  [35790853,169943076,25165985,167780419,33816613,65077378] (by decide+kernel)

theorem nc7X (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 80 ⟨3,0,3,0⟩
  [8527877,42016804,14680225,44048451,10747941,21037186] (by decide+kernel)

theorem nc70 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 60 ⟨2,3,0,1⟩
  [14819333,23077892,12780549] (by decide+kernel)

theorem nc7W (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 720 ⟨3,1,1,1⟩
  [19013637,104866820,83959844,12583073,41951299,8586245,8650789,44105858,128058404,41944162] (by decide+kernel)

theorem nc72 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 7 ⟨1,6,0,0⟩
  [31531014,8650759] (by decide+kernel)

theorem nc7Z (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 210 ⟨2,4,1,0⟩
  [29433862,8650759,176168997,90374182] (by decide+kernel)

theorem ncg1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 840 ⟨3,2,2,0⟩
  [176234502,17039367,530587685,295895078,880934981,146800771,589365348] (by decide+kernel)

theorem ncf9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 280 ⟨4,0,3,0⟩
  [90251270,19136519,176168997,205717542,530710597,148897923,440467556] (by decide+kernel)

theorem ncg0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 840 ⟨3,3,0,1⟩
  [90251270,6553607,117572614,90179589] (by decide+kernel)

theorem ncf8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-5) ∣ T (D0000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 5 2520 ⟨4,1,1,1⟩
  [119611398,8650759,352329765,176292870,119734310,176162821,528613445,146800771,589365348,882967589,440403012] (by decide+kernel)

theorem nc7Y (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 7 ⟨2,6,0,0⟩
  [4268039] (by decide+kernel)

theorem nc7V (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 210 ⟨3,4,1,0⟩
  [4268039,31465510] (by decide+kernel)

theorem nc7T (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 420 ⟨4,2,2,0⟩
  [4268039,60825638,29491270] (by decide+kernel)

theorem nc7Q (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 56 ⟨5,0,3,0⟩
  [4268039,90185766,58851398,31522917] (by decide+kernel)

theorem nc7S (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 210 ⟨4,3,0,1⟩
  [6365191,4326407] (by decide+kernel)

theorem nc7P (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D00000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 504 ⟨5,1,1,1⟩
  [18948103,29368358,16909319,31523878] (by decide+kernel)

theorem nc7U (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 28 ⟨3,6,0,0⟩
  [4202504] (by decide+kernel)

theorem nc7R (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 140 ⟨4,4,1,0⟩
  [4202504,6422568] (by decide+kernel)

theorem ncf7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 336 ⟨5,2,2,0⟩
  [12591112,19005480,16842823] (by decide+kernel)

theorem ncf5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 112 ⟨6,0,3,0⟩
  [58728456,90308648,125894727,60817510] (by decide+kernel)

theorem ncf6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 336 ⟨5,3,0,1⟩
  [6299656,4260872] (by decide+kernel)

theorem ncf4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 7-6) ∣ T (D000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 7 6 672 ⟨6,1,1,1⟩
  [31465480,21038088,16908328,35652647] (by decide+kernel)

theorem force8_222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 8 ⟨0,0,3,0⟩
  [12722240,6553696] (by decide+kernel)

theorem ncj3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,1,1,1⟩
  [6301696,8463392,8528897,8593441,10748961] (by decide+kernel)

theorem ncj2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D1122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,2,2,0⟩
  [18882656,12714112,50405441,52568098,35848289,25428034] (by decide+kernel)

theorem nci8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D0222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 16 ⟨1,0,3,0⟩
  [8396896,6422656] (by decide+kernel)

theorem ncj1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D1113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 24 ⟨0,3,0,1⟩
  [18882656,19079171,6422656,52503554,16780289,33621088,17040387,27265088] (by decide+kernel)

theorem nci7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-4) ∣ T (D0123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 4 144 ⟨1,1,1,1⟩
  [52437088,4325504,50405441,16780289,52438049,50398304,19071073,27265088] (by decide+kernel)

theorem ncj0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D11112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 2 ⟨0,4,1,0⟩
  [4399108,8396897,16916515,27336770,6422657,6619172,8585314] (by decide+kernel)

theorem nci6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D01122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 120 ⟨1,2,2,0⟩
  [12648608,41951329,128000066,65142913,84082786] (by decide+kernel)

theorem nci2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D00222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 16 ⟨2,0,3,0⟩
  [8396897,6422657] (by decide+kernel)

theorem nci5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D01113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 24 ⟨1,3,0,1⟩
  [14884868,35726339,12846084,8391682] (by decide+kernel)

theorem nci1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D00123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 1440 ⟨2,1,1,1⟩
  [39911584,211820641,251732034,62915712,104988801,83889154,253764642,86179938] (by decide+kernel)

theorem nci9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 1 ⟨0,6,0,0⟩
  [27402245,4521990,125838340,65079300] (by decide+kernel)

theorem nci4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 10 ⟨1,4,1,0⟩
  [21110789,85992452,6291617,23330853,21037186,42010628,42139716,44171363] (by decide+kernel)

theorem nbI9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 120 ⟨2,2,2,0⟩
  [27402245,167781380,44113956,16777377,25428005,65077378,86050820,44236868,84017251] (by decide+kernel)

theorem force8_000222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 80 ⟨3,0,3,0⟩
  [25305093,128000036,14680225,125837379,27525157,62980226,126025796,170000483] (by decide+kernel)

theorem nbI8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 240 ⟨2,3,0,1⟩
  [81928197,230695940,107028516,23068833,125837379,117638149,40108069,125894786,211879940,209911876,253886563,128058404,44041314,125831203] (by decide+kernel)

theorem nbI7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-5) ∣ T (D000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 5 480 ⟨3,1,1,1⟩
  [6430725,148907012,188817444,12583073,127934531,19072005,21233701,86048898,125896708,128122948,167903331,44172324,41944162,44042275] (by decide+kernel)

theorem nci3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 7 ⟨1,6,0,0⟩
  [31596550,8716295] (by decide+kernel)

theorem nci0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 210 ⟨2,4,1,0⟩
  [29499398,8716295,176234533,90439718] (by decide+kernel)

theorem nch8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 840 ⟨3,2,2,0⟩
  [58859526,17104903,178520102,442507332,352518213] (by decide+kernel)

theorem nch4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,0,3,0⟩
  [60956678,69533703,706813989,528744486,1321214020,90177698,706936901] (by decide+kernel)

theorem nch7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 420 ⟨3,3,0,1⟩
  [31596550,6619143,90186757,58917894] (by decide+kernel)

theorem nch3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D0000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 840 ⟨4,1,1,1⟩
  [90316806,10813447,60826629,176234533,117638150,29622310,295830565,146802724] (by decide+kernel)

theorem nch9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 28 ⟨2,6,0,0⟩
  [35725319,12845064] (by decide+kernel)

theorem nch6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 280 ⟨3,4,1,0⟩
  [12845064,117448742,69402663] (by decide+kernel)

theorem nbI6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,2,2,0⟩
  [302063623,71565320,706748454,740491303,1761738822,1176567909,293601412] (by decide+kernel)

theorem force8_00000222 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 224 ⟨5,0,3,0⟩
  [69279751,35913736,117448742,268632103,589430854,469827685,148897924] (by decide+kernel)

theorem nbI5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 1680 ⟨4,3,0,1⟩
  [102834183,14942216,167904263,119539718] (by decide+kernel)

theorem nbI4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-6) ∣ T (D00000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 6 2016 ⟨5,1,1,1⟩
  [102834183,17039368,234889254,167904263,170065959,117442566,587333702,589365349,146800772,706806822,352322629] (by decide+kernel)

theorem nch5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 28 ⟨3,6,0,0⟩
  [4268040] (by decide+kernel)

theorem nch2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 280 ⟨4,4,1,0⟩
  [4268040,18882599] (by decide+kernel)

theorem nch0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 336 ⟨5,2,2,0⟩
  [4268040,35659815,16908359] (by decide+kernel)

theorem ncg7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 224 ⟨6,0,3,0⟩
  [29433864,354426919,251789383,119603302] (by decide+kernel)

theorem ncg9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 336 ⟨5,3,0,1⟩
  [6365192,4326408] (by decide+kernel)

theorem ncg6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 672 ⟨6,1,1,1⟩
  [23142408,33562663,21103624,35718183] (by decide+kernel)

theorem nch1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 84 ⟨4,6,0,0⟩
  [4202505] (by decide+kernel)

theorem ncg8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 252 ⟨5,4,1,0⟩
  [4202505,6422569] (by decide+kernel)

theorem nbI3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 1008 ⟨6,2,2,0⟩
  [29368329,44171305,37814344] (by decide+kernel)

theorem nbI1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 96 ⟨7,0,3,0⟩
  [50339849,86114345,113311816,52428903] (by decide+kernel)

theorem nbI2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 504 ⟨6,3,0,1⟩
  [6299657,4260873] (by decide+kernel)

theorem nbI0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 8-7) ∣ T (D0000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 8 7 864 ⟨7,1,1,1⟩
  [35659785,25232393,21102633,39846952] (by decide+kernel)

theorem ncn0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (D222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 4 8 ⟨0,0,3,0⟩
  [14696480,12722240,6553696] (by decide+kernel)

theorem ncm9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-4) ∣ T (D123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 4 24 ⟨0,1,1,1⟩
  [10502176,6301696,8463392,8528897,8593441,10748961] (by decide+kernel)

theorem ncm8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D1122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨0,2,2,0⟩
  [100679713,16851040,6488192,52568129,52633634,25493570] (by decide+kernel)

theorem ncm4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D0222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 16 ⟨1,0,3,0⟩
  [8462432,6488192] (by decide+kernel)

theorem ncm7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D1113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 36 ⟨0,3,0,1⟩
  [18948192,27533315,4391040,25175104,37758977,77734914,18877472,25494531] (by decide+kernel)

theorem ncm3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D0123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 72 ⟨1,1,1,1⟩
  [25182241,18948192,4391040,25175104,12593153,10488864,27337761] (by decide+kernel)

theorem ncm6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D11112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 10 ⟨0,4,1,0⟩
  [44056579,21176324,6357152,21102721,23396388,44236898,42205251] (by decide+kernel)

theorem ncm2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D01122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨1,2,2,0⟩
  [25182211,18882657,52568099,50405442,12714113,35848290,25428035] (by decide+kernel)

theorem ncl8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D00222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 80 ⟨2,0,3,0⟩
  [44056579,4260000,83894369,84025379,128000066,65142913,84082786,44302403] (by decide+kernel)

theorem ncm1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D01113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 24 ⟨1,3,0,1⟩
  [10502147,6496260,8454304,18882657,16916515,25239618,14681216,14811265,4457476,8391682,52438050,10747971,33621089] (by decide+kernel)

theorem ncl7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-5) ∣ T (D00123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 5 720 ⟨2,1,1,1⟩
  [211828739,63119364,33620128,337649761,251732995,86122531,629219394,65012864,63045761,65274884,41946114,505422882,253952098,42205251,251724897] (by decide+kernel)

theorem ncm5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 1 ⟨0,6,0,0⟩
  [62930948,27467781,4587526] (by decide+kernel)

theorem ncm0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 10 ⟨1,4,1,0⟩
  [104873988,19079173,10485952,107094052,44048482,37814433,125902915,17104933,44171394] (by decide+kernel)

theorem ncl6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 120 ⟨2,2,2,0⟩
  [251674628,52633605,10485952,253894692,85991522,50397345,251732035,50659365,65142914] (by decide+kernel)

theorem ncl2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 80 ⟨3,0,3,0⟩
  [125845508,27467781,10485952,128065572,37814433,125902915,25493541,65142914] (by decide+kernel)

theorem ncl5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 180 ⟨2,3,0,1⟩
  [188760068,77799429,190915588,75760645,41946115] (by decide+kernel)

theorem ncl1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 1440 ⟨3,1,1,1⟩
  [1386233860,289611781,75497664,125903876,1258430500,251666530,379650209,1134633027,40109061,254083109,440533122,41946115,253764643,62915713] (by decide+kernel)

theorem ncl9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 7 ⟨1,6,0,0⟩
  [60956678,12910599,176169989,90245125] (by decide+kernel)

theorem ncl4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 70 ⟨2,4,1,0⟩
  [88219654,8716295,236987397,149159974,31457442,117508101,293797957,146866307,295829604] (by decide+kernel)

theorem ncl0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨3,2,2,0⟩
  [178397190,35979271,704652293,178331685,411303974,176160930,354486277,883097669,736166019,1174536292] (by decide+kernel)

theorem nbJ9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 280 ⟨4,0,3,0⟩
  [146939910,17104903,530653221,266600486,440410180,90177698,881000517,440467587,1029832804] (by decide+kernel)

theorem nck9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨3,3,0,1⟩
  [119676934,12910599,528491525,530653221,293798918,266600486,440410180,90177698,618727429,881000517,440467587,883032164,440404004,442565700] (by decide+kernel)

theorem nbJ8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-6) ∣ T (D0000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 6 840 ⟨4,1,1,1⟩
  [60956678,6619143,236987397,469835813,88342566,295706692,29360290,264308741,295895109,148963459,293732452,295830565,148899876,293667908] (by decide+kernel)

theorem ncl3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 28 ⟨2,6,0,0⟩
  [35790855,12910600] (by decide+kernel)

theorem nck8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 280 ⟨3,4,1,0⟩
  [12910600,117514278,69468199] (by decide+kernel)

theorem nck6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 1680 ⟨4,2,2,0⟩
  [33693703,63242248,234954790,405012519,706748485,587399238] (by decide+kernel)

theorem nck2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 2240 ⟨5,0,3,0⟩
  [218243079,241500168,1763778598,1157890087,2113937477,1176698950,119537827] (by decide+kernel)

theorem nck5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 840 ⟨4,3,0,1⟩
  [19013639,15007752,119546886,84083719] (by decide+kernel)

theorem nck1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D00000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 504 ⟨5,1,1,1⟩
  [39985159,15007752,60826630,88154150,84083719,25428007,178390054,88082469] (by decide+kernel)

theorem nck7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 84 ⟨3,6,0,0⟩
  [39919624,17039369] (by decide+kernel)

theorem nck4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 420 ⟨4,4,1,0⟩
  [14753800,17039369,100671527,65208360] (by decide+kernel)

theorem nbJ7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 336 ⟨5,2,2,0⟩
  [50405384,21233673,102768679,170065960,352452679,237043814,58720389] (by decide+kernel)

theorem nbJ5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 672 ⟨6,0,3,0⟩
  [190914568,174325769,301998119,1132658728,2267152455,1761673318,530579589] (by decide+kernel)

theorem nbJ6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 1008 ⟨5,3,0,1⟩
  [39919624,10747913,75629576,52430855] (by decide+kernel)

theorem nbJ4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-7) ∣ T (D000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 7 2016 ⟨6,1,1,1⟩
  [102834184,29622281,201334823,188875784,253952040,100665351,755105863,706805862,176160901,706806823,352322630] (by decide+kernel)

theorem nck3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 84 ⟨4,6,0,0⟩
  [4268041] (by decide+kernel)

theorem nck0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 420 ⟨5,4,1,0⟩
  [4268041,14688296] (by decide+kernel)

theorem ncj8 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 336 ⟨6,2,2,0⟩
  [4268041,27271208,12714056] (by decide+kernel)

theorem ncj5 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 96 ⟨7,0,3,0⟩
  [16850953,153100328,113377352,52494439] (by decide+kernel)

theorem ncj7 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 504 ⟨6,3,0,1⟩
  [6365193,4326409] (by decide+kernel)

theorem ncj4 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D0000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 288 ⟨7,1,1,1⟩
  [10559497,12591144,8520713,14746664] (by decide+kernel)

theorem ncj9 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000111111 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 210 ⟨5,6,0,0⟩
  [4202506] (by decide+kernel)

theorem ncj6 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000011112 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 420 ⟨6,4,1,0⟩
  [4202506,6422570] (by decide+kernel)

theorem nbJ3 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000001122 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 720 ⟨7,2,2,0⟩
  [16785418,27394090,21037129] (by decide+kernel)

theorem nbJ1 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000000222 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 120 ⟨8,0,3,0⟩
  [62922762,115474474,146866249,65011816] (by decide+kernel)

theorem nbJ2 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000001113 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 720 ⟨7,3,0,1⟩
  [6299658,4260874] (by decide+kernel)

theorem nbJ0 (hi : Raw.index H≤6) (ht : pd 3 (D3 H)=0)
    (h : z^m ∣ T H) : z^(min m 9-8) ∣ T (D00000000123 H) :=
 sixEarned α β hi h [⟨0,0,0,2⟩] ⟨ht,True.intro⟩ 9 8 1080 ⟨8,1,1,1⟩
  [39854090,29426698,25296938,44041257] (by decide+kernel)

end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
section
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem budget7(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤9 →
   ∀i,lineX (pin i)^(min (μ i) 7-(7-(11-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1310710≤(∑i,(7-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:10≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(11-v.degree)/2
 let val:=fun i=>min (μ i) 7-(7-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(7-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
theorem budget8(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤10 →
   ∀i,lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1441781≤(∑i,(8-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:11≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(12-v.degree)/2
 let val:=fun i=>min (μ i) 8-(8-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(8-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
theorem budget9(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)(hb:H.totalDegree≤16)
  (hd:131071≤d)
  (drop:∀(x:Shape),ord x=6→x 3≤1→x.degree≤11 →
   ∀i,lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2))∣tube (pin i) (msg i) (cut x H)):
  1572852≤(∑i,(9-μ i))+altitude d H:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y=>ord y)
 have hs:(H.support.filter fun x=>ord x=6).Nonempty:=
  ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
 obtain⟨v,hv,hmax⟩:=exists_max_image _ (fun x=>x.degree) hs
 obtain⟨hv,hq⟩:=mem_filter.mp hv
 have hn:=cut_ne hv ((le_totalDegree hv).trans hb)
 have hcost:=cut_cost hn d
 have hs:=cut_flat hq (fun y hy hy'=>hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
 have hh:=Nat.mul_le_mul_left v.degree hd
 by_cases hl:12≤v.degree
 · omega
 have ht':v 3≤1:=by
  rw[←Clipped.tag_eq]
  exact(Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 let R:=(13-v.degree)/2
 let val:=fun i=>min (μ i) 9-(9-R)
 have hr:=roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _=>
  line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
 have hv:R*262144≤(∑i,(9-μ i)) + ∑i,val i:=by
  have he:R*262144= ∑_i:ι,R:=by simp[hc,Nat.mul_comm]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold val R;omega)
 have he:=Raw.ceiling d _ y hy
 unfold R at hv
 omega
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
theorem reserve7 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d) :
    1310710 ≤ (∑ i,(7-μ i)) + altitude d H := by
  apply budget7 hi hc hp hu ht hb hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact nc8b _ _ hu.le hz hh
    · exact nc75 _ _ hu.le hz hh
    · exact ncg3 _ _ hu.le hz hh
    · exact nc7X _ _ hu.le hz hh
    · exact ncf9 _ _ hu.le hz hh
    · exact nc7Q _ _ hu.le hz hh
    · exact ncf5 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact nc8a _ _ hu.le hz hh
    · exact nc74 _ _ hu.le hz hh
    · exact ncg2 _ _ hu.le hz hh
    · exact nc7W _ _ hu.le hz hh
    · exact ncf8 _ _ hu.le hz hh
    · exact nc7P _ _ hu.le hz hh
    · exact ncf4 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact nc79 _ _ hu.le hz hh
    · exact ncg5 _ _ hu.le hz hh
    · exact nc71 _ _ hu.le hz hh
    · exact ncg1 _ _ hu.le hz hh
    · exact nc7T _ _ hu.le hz hh
    · exact ncf7 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact nc78 _ _ hu.le hz hh
    · exact ncg4 _ _ hu.le hz hh
    · exact nc70 _ _ hu.le hz hh
    · exact ncg0 _ _ hu.le hz hh
    · exact nc7S _ _ hu.le hz hh
    · exact ncf6 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact nc77 _ _ hu.le hz hh
    · exact nc73 _ _ hu.le hz hh
    · exact nc7Z _ _ hu.le hz hh
    · exact nc7V _ _ hu.le hz hh
    · exact nc7R _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤3 := by omega
    interval_cases x 0
    · exact nc76 _ _ hu.le hz hh
    · exact nc72 _ _ hu.le hz hh
    · exact nc7Y _ _ hu.le hz hh
    · exact nc7U _ _ hu.le hz hh
theorem reserve8 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d) :
    1441781 ≤ (∑ i,(8-μ i)) + altitude d H := by
  apply budget8 hi hc hp hu ht hb hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_222 _ _ hu.le hz hh
    · exact nci8 _ _ hu.le hz hh
    · exact nci2 _ _ hu.le hz hh
    · exact force8_000222 _ _ hu.le hz hh
    · exact nch4 _ _ hu.le hz hh
    · exact force8_00000222 _ _ hu.le hz hh
    · exact ncg7 _ _ hu.le hz hh
    · exact nbI1 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncj3 _ _ hu.le hz hh
    · exact nci7 _ _ hu.le hz hh
    · exact nci1 _ _ hu.le hz hh
    · exact nbI7 _ _ hu.le hz hh
    · exact nch3 _ _ hu.le hz hh
    · exact nbI4 _ _ hu.le hz hh
    · exact ncg6 _ _ hu.le hz hh
    · exact nbI0 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncj2 _ _ hu.le hz hh
    · exact nci6 _ _ hu.le hz hh
    · exact nbI9 _ _ hu.le hz hh
    · exact nch8 _ _ hu.le hz hh
    · exact nbI6 _ _ hu.le hz hh
    · exact nch0 _ _ hu.le hz hh
    · exact nbI3 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncj1 _ _ hu.le hz hh
    · exact nci5 _ _ hu.le hz hh
    · exact nbI8 _ _ hu.le hz hh
    · exact nch7 _ _ hu.le hz hh
    · exact nbI5 _ _ hu.le hz hh
    · exact ncg9 _ _ hu.le hz hh
    · exact nbI2 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact ncj0 _ _ hu.le hz hh
    · exact nci4 _ _ hu.le hz hh
    · exact nci0 _ _ hu.le hz hh
    · exact nch6 _ _ hu.le hz hh
    · exact nch2 _ _ hu.le hz hh
    · exact ncg8 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact nci9 _ _ hu.le hz hh
    · exact nci3 _ _ hu.le hz hh
    · exact nch9 _ _ hu.le hz hh
    · exact nch5 _ _ hu.le hz hh
    · exact nch1 _ _ hu.le hz hh
theorem reserve9 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hd : 131071≤d) :
    1572852 ≤ (∑ i,(9-μ i)) + altitude d H := by
  apply budget9 hi hc hp hu ht hb hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact ncn0 _ _ hu.le hz hh
    · exact ncm4 _ _ hu.le hz hh
    · exact ncl8 _ _ hu.le hz hh
    · exact ncl2 _ _ hu.le hz hh
    · exact nbJ9 _ _ hu.le hz hh
    · exact nck2 _ _ hu.le hz hh
    · exact nbJ5 _ _ hu.le hz hh
    · exact ncj5 _ _ hu.le hz hh
    · exact nbJ1 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact ncm9 _ _ hu.le hz hh
    · exact ncm3 _ _ hu.le hz hh
    · exact ncl7 _ _ hu.le hz hh
    · exact ncl1 _ _ hu.le hz hh
    · exact nbJ8 _ _ hu.le hz hh
    · exact nck1 _ _ hu.le hz hh
    · exact nbJ4 _ _ hu.le hz hh
    · exact ncj4 _ _ hu.le hz hh
    · exact nbJ0 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncm8 _ _ hu.le hz hh
    · exact ncm2 _ _ hu.le hz hh
    · exact ncl6 _ _ hu.le hz hh
    · exact ncl0 _ _ hu.le hz hh
    · exact nck6 _ _ hu.le hz hh
    · exact nbJ7 _ _ hu.le hz hh
    · exact ncj8 _ _ hu.le hz hh
    · exact nbJ3 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncm7 _ _ hu.le hz hh
    · exact ncm1 _ _ hu.le hz hh
    · exact ncl5 _ _ hu.le hz hh
    · exact nck9 _ _ hu.le hz hh
    · exact nck5 _ _ hu.le hz hh
    · exact nbJ6 _ _ hu.le hz hh
    · exact ncj7 _ _ hu.le hz hh
    · exact nbJ2 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncm6 _ _ hu.le hz hh
    · exact ncm0 _ _ hu.le hz hh
    · exact ncl4 _ _ hu.le hz hh
    · exact nck8 _ _ hu.le hz hh
    · exact nck4 _ _ hu.le hz hh
    · exact nck0 _ _ hu.le hz hh
    · exact ncj6 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact ncm5 _ _ hu.le hz hh
    · exact ncl9 _ _ hu.le hz hh
    · exact ncl3 _ _ hu.le hz hh
    · exact nck7 _ _ hu.le hz hh
    · exact nck3 _ _ hu.le hz hh
    · exact ncj9 _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
section
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
set_option Elab.async false

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
def summit (H : Form k) :=
  (H.support.filter fun x => ord x=6).sup fun x => x.degree

theorem plusBudget8 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=0) (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤10 →
      ∀ i, lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1572852 ≤ (∑ i,(8-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 11≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (12-v.degree)/2
  let val := fun i => min (μ i) 8-(8-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(8-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  omega
theorem plusReserve8 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=0) (hd : 131071≤d) :
    1572852 ≤ (∑ i,(8-μ i)) + altitude d H := by
  apply plusBudget8 hi hc hp hu ht hb hpv hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_222 _ _ hu.le hz hh
    · exact nci8 _ _ hu.le hz hh
    · exact nci2 _ _ hu.le hz hh
    · exact force8_000222 _ _ hu.le hz hh
    · exact nch4 _ _ hu.le hz hh
    · exact force8_00000222 _ _ hu.le hz hh
    · exact ncg7 _ _ hu.le hz hh
    · exact nbI1 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncj3 _ _ hu.le hz hh
    · exact nci7 _ _ hu.le hz hh
    · exact nci1 _ _ hu.le hz hh
    · exact nbI7 _ _ hu.le hz hh
    · exact nch3 _ _ hu.le hz hh
    · exact nbI4 _ _ hu.le hz hh
    · exact ncg6 _ _ hu.le hz hh
    · exact nbI0 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncj2 _ _ hu.le hz hh
    · exact nci6 _ _ hu.le hz hh
    · exact nbI9 _ _ hu.le hz hh
    · exact nch8 _ _ hu.le hz hh
    · exact nbI6 _ _ hu.le hz hh
    · exact nch0 _ _ hu.le hz hh
    · exact nbI3 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncj1 _ _ hu.le hz hh
    · exact nci5 _ _ hu.le hz hh
    · exact nbI8 _ _ hu.le hz hh
    · exact nch7 _ _ hu.le hz hh
    · exact nbI5 _ _ hu.le hz hh
    · exact ncg9 _ _ hu.le hz hh
    · exact nbI2 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact ncj0 _ _ hu.le hz hh
    · exact nci4 _ _ hu.le hz hh
    · exact nci0 _ _ hu.le hz hh
    · exact nch6 _ _ hu.le hz hh
    · exact nch2 _ _ hu.le hz hh
    · exact ncg8 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact nci9 _ _ hu.le hz hh
    · exact nci3 _ _ hu.le hz hh
    · exact nch9 _ _ hu.le hz hh
    · exact nch5 _ _ hu.le hz hh
    · exact nch1 _ _ hu.le hz hh
theorem plusBudget9 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hd : 131071≤d)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤11 →
      ∀ i, lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1703923 ≤ (∑ i,(9-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn d
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hh := Nat.mul_le_mul_left v.degree hd
  by_cases hl : 12≤v.degree
  · omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (13-v.degree)/2
  let val := fun i => min (μ i) 9-(9-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(9-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling d _ y hy
  unfold R at hv
  omega
theorem plusReserve9 (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hd : 131071≤d) :
    1703923 ≤ (∑ i,(9-μ i)) + altitude d H := by
  apply plusBudget9 hi hc hp hu ht hb hpv hd
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases := Aster71.CardCases19.pick6 (x 1) (x 2) (x 3) hx h₃
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact ncn0 _ _ hu.le hz hh
    · exact ncm4 _ _ hu.le hz hh
    · exact ncl8 _ _ hu.le hz hh
    · exact ncl2 _ _ hu.le hz hh
    · exact nbJ9 _ _ hu.le hz hh
    · exact nck2 _ _ hu.le hz hh
    · exact nbJ5 _ _ hu.le hz hh
    · exact ncj5 _ _ hu.le hz hh
    · exact nbJ1 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact ncm9 _ _ hu.le hz hh
    · exact ncm3 _ _ hu.le hz hh
    · exact ncl7 _ _ hu.le hz hh
    · exact ncl1 _ _ hu.le hz hh
    · exact nbJ8 _ _ hu.le hz hh
    · exact nck1 _ _ hu.le hz hh
    · exact nbJ4 _ _ hu.le hz hh
    · exact ncj4 _ _ hu.le hz hh
    · exact nbJ0 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncm8 _ _ hu.le hz hh
    · exact ncm2 _ _ hu.le hz hh
    · exact ncl6 _ _ hu.le hz hh
    · exact ncl0 _ _ hu.le hz hh
    · exact nck6 _ _ hu.le hz hh
    · exact nbJ7 _ _ hu.le hz hh
    · exact ncj8 _ _ hu.le hz hh
    · exact nbJ3 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact ncm7 _ _ hu.le hz hh
    · exact ncm1 _ _ hu.le hz hh
    · exact ncl5 _ _ hu.le hz hh
    · exact nck9 _ _ hu.le hz hh
    · exact nck5 _ _ hu.le hz hh
    · exact nbJ6 _ _ hu.le hz hh
    · exact ncj7 _ _ hu.le hz hh
    · exact nbJ2 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact ncm6 _ _ hu.le hz hh
    · exact ncm0 _ _ hu.le hz hh
    · exact ncl4 _ _ hu.le hz hh
    · exact nck8 _ _ hu.le hz hh
    · exact nck4 _ _ hu.le hz hh
    · exact nck0 _ _ hu.le hz hh
    · exact ncj6 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact ncm5 _ _ hu.le hz hh
    · exact ncl9 _ _ hu.le hz hh
    · exact ncl3 _ _ hu.le hz hh
    · exact nck7 _ _ hu.le hz hh
    · exact nck3 _ _ hu.le hz hh
    · exact ncj9 _ _ hu.le hz hh
end LineEight
end Triple
end Aster71.Contact
end
end SlopeRows
end
end
section
set_option Elab.async false
section
set_option linter.all false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
namespace Aster71.Hinge.Four
open Finset Contact
variable{a w p n m k P R v r j b t x z e δ:ℕ}
theorem tail_shift(hv:m+P+R≤a+v)(hp:2≤P)(hb:b≤a)(hj:j≤m):
  tail a m P R≤tail (a-b) (m-j) (P-2) R+triangle (R+1)*(v*(j+2-b)):=by
 unfold tail tailLoss
 refine tail_mono _ fun d t _ _=> ?_
 refine(loss_lip _ _ _).trans (Nat.add_le_add_left ?_ _)
 exact Nat.mul_le_mul (by omega) (by omega)
theorem wide_shift(hp:2≤p)(hw:2*p≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-4) (p-2) (m-j) +
   tower w p*(peak a w p m*(j+2-b)):=by
 rw[correction,correction,tower,show(w-4)/2-(p-2)=w/2-p by omega,sum_mul,
  ←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-4-2*(p-2+1+i)=w-2*(p+1+i) by omega,
  show p-2+1+i=p+1+i-2 by omega]
 exact tail_shift (by unfold peak;omega) (by omega) hb hj
theorem narrow_shift(hp:1≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m):
  correction a w p m≤correction (a-b) (w-4) (p-1) (m-j) +
   tower w p*(peak a w p m*(j+2-b)) +
   triangle (w-2*(p+1)+1)*triangle (peak a w p m-1):=by
 have h:=wide_shift (p:=p+1) (by omega) hw hb hj
 rw[show p+1-2=p-1 by omega] at h
 have h₁:correction a w p m=correction a w (p+1) m+tail a m (p+1) (w-2*(p+1)):=by
  unfold correction
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  simp only[Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,Nat.add_left_comm 1]
 have h₂:tower w (p+1)≤tower w p:=by
  unfold tower
  rw[show w/2-p=w/2-(p+1)+1 by omega,sum_range_succ']
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine sum_le_sum fun i _=> ?_
  rw[show p+1+(i+1)=p+1+1+i by omega]
 rw[h₁]
 refine Nat.add_le_add (h.trans (Nat.add_le_add_left ?_ _)) (tail_max (by unfold peak;omega))
 exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (by unfold peak;omega))
def budgetTail(a w p m b r j:ℕ):=
 let v:=peak a w p m
 rows w p*(v*(j+2-b)) +
  (if r=1 then tri (w-2*(p+1)+1)*tri (v-1) else 0)
theorem both(hp:2≤p)(hw:2*(p+1)≤w)(hb:b≤a)(hj:j≤m)(hr:r=1∨r=2):
  correction a w p m≤correction (a-b) (w-4) (p-r) (m-j)+budgetTail a w p m b r j:=by
 simp only[budgetTail,rows_eq (by omega:2*p≤w),tri_eq]
 rcases hr with rfl | rfl
 · rw[if_pos rfl,←Nat.add_assoc]
   exact narrow_shift (by omega) hw hb hj
 · rw[if_neg (by decide:¬ (2:ℕ)=1),Nat.add_zero]
   exact wide_shift hp (by omega) hb hj
def penalty(a w k m b j:ℕ):=
 Trim.changeFee (w-3*(k+1)) (w-4-3*(k-1+1)) (Trim.arg w m a k)
  (Trim.arg (w-4) (m-j) (a-b) (k-1))
theorem error_shift(b j:ℕ)(hw:4≤w)(hk:1≤k)(a m:ℕ):
  Trim.errorFix (a-b) (w-4) (k-1) (m-j)≤Trim.errorFix a w k m+penalty a w k m b j:=by
 unfold Trim.errorFix penalty
 exact Trim.change_bound (by omega) (by omega)
def approved(a w k p b r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-4) (k-1) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧1≤k∧2≤p∧2*(p+1)≤w∧(r=1∨r=2) ∧
   value a w k p m+12*(penalty a w k m b j+budgetTail a w p m b r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-4) (k-1) (p-r) (m-j))
theorem approved_le(h:approved a w k p b r m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-4) (k-1) (p-r) (m-j):=by
 simp only[approved,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hr,hg⟩:=h
 have x:=bill_value (allowed_scope h₁)
 have y:=bill_value (allowed_scope h₂)
 have u:=both hp hw hb hj hr
 have v:=error_shift b j (by omega:4≤w) hk a m
 omega
end Aster71.Hinge.Four
noncomputable section
namespace Aster71.Bevel.Four
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
def bulkTest(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 decide (t₀=1∧u=4∧3*z≤w∧3*(z-1)≤w-4) && Hinge.Four.approved a w z p b r₀ m δ j
theorem bulkTest_sound(hh:bulkTest b u a w z p t₀ r₀ m j δ=true):
  bulk a w z p m≤δ+bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 simp only[bulkTest,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨rfl,rfl,hz,hk⟩,hh⟩:=hh
 rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
 exact Hinge.Four.approved_le hh
def rebateTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTest b u a w z p t₀ r₀ m j (income-out)
theorem rebate_sound(hc:Y₁≤Y₀)(h:Fits a w z p Y₀ m)
  (h':Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  bill a w z p (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[rebateTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
 have hb:=bulkTest_sound he.2
 rw[add_comm δ]
 refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold bulk at hb
 unfold shock at he hb
 omega
variable{B:ℕ}
def trim(B:ℕ)(a w z p y r t j:ℕ):=
 min y (min (a-B-t) (min ((a+4*p-t-w)/3)
  (min ((a-B+4*(p-r)-(t-j)-(w-4))/3)
   (min (a+2*(z+p)-t-w) (a-B+2*(z-1+(p-r))-(t-j)-(w-4))))))
def clipped(B:ℕ)(a w z p y l r t j δ:ℕ):=
 let h:=trim B a w z p y r t j
 let v:=h+l-(B+4)
 decide ((B+4)≤h+l∧v≤h) &&
  checksFit a w z p h t && checksFit (a-B) (w-4) (z-1) (p-r) v (t-j) &&
  rebateTest B 4 a w z p 1 r h v t j δ
def bare(w t j:ℕ):=2*t<3*w∨2*(t-j)<3*(w-4)
instance (w t j:ℕ):Decidable (bare w t j):=by unfold bare;infer_instance
def testOne(B:ℕ)(a w z p y l r t j δ:ℕ):=
 if bare w t j then Flat.testOrder B 4 a w y l t j δ else clipped B a w z p y l r t j δ
def extra(_a _w _z _p _y _l _r _t _j:ℕ):=(0:ℕ)
def need(B:ℕ):=
 max (262144*158+2800529*(B-2)+241*(131071*(B-2)))
  (max (262144*318+2800529*min (B-3) 5+241*(131071*(B-3)))
   (262144*397+2800529*min (B-4) 4+241*(131071*(B-4))))
def coupon(B:ℕ)(rare:Bool)(j:ℕ):ℕ:=
 if rare then 160*(B+4-j) else B-2-j
def base(B:ℕ)(rare:Bool)(l:ℕ):ℕ:=
 if rare then 160*(B+4)*262144-need B else
  if B=10 then (if 14≤l then 524288 else 262142)
  else if B=11 then (if 14≤l then 262144 else 0) else 262144
def rate(B:ℕ)(rare:Bool):ℕ:=
 if rare then 241 else if B=10 then 2 else 1
def credit(B:ℕ)(rare:Bool)(_l _r i:ℕ):ℕ:=
 base B rare _l-rate B rare*(i-131071*B)
def tariff(B:ℕ)(rare:Bool)(f i δ:ℕ):ℕ:=
 δ+rate B rare*f*(i-131071*B)
variable{rare:Bool}
def checkAt(B:ℕ)(rare:Bool)(a w z p y l r m e U f j:ℕ):=
 decide (B≤a∧4≤w∧1≤z∧r≤p∧l≤a+w-y∧coupon B rare 0*f≤U) &&
 Flat.hotTest (a-B) (w-4) m && hotTest (a-B) (w-4) (z-1) (p-r) m &&
 testOne B a w z p y l r (m-e*j) j (U-coupon B rare j*f)
def meter(B:ℕ)(rare:Bool)(a w z p y l r m e U f:ℕ):=
 Flat.check (fun j=>
  let x:=extra a w z p y l r (m-e*j) j
  checkAt B rare (a+x) w z p (y+x) l r m e U f j) (B+5)
def height(B:ℕ)(a w z p y r t j:ℕ):=
 if bare w t j then Flat.localCap B 4 a w y t else a+w-trim B a w z p y r t j
def column(w z t j:ℕ):=if bare w t j then w-4 else z
def localRank[CharP k 2130706433](B:ℕ)(H:Form k)(α β:k)(a w z p y d N t g h l:ℕ):=
 finrank k ((stock k a w z p (a+w-y) d N).map (modTestC H α β (a-B) (w-4) g h l t))
theorem local_fee_at[CharP k 2130706433](hH:H∈frame k B 4 1 r l)
  (hu:Raw.index H=4)(h:checkAt B rare a w z p Y₀ l r m e n f j=true)
  (hp:Precision α β H j)(hj:j≤(B+4))(d N:ℕ):
  localRank B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l)+coupon B rare j*f≤n:=by
 simp only[checkAt,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hb,hw,hz,hr,hl,hn⟩,ht⟩,hc⟩,he⟩:=h
 have hpay:=Nat.mul_le_mul_right f (show coupon B rare j≤coupon B rare 0 by unfold coupon;split_ifs<;>omega)
 suffices hh:localRank B H α β a w z p Y₀ d N (m-e*j) (column w (z-1) (m-e*j) j) (column w (p-r) (m-e*j) j) (height B a w z p Y₀ r (m-e*j) j-l)≤n-coupon B rare j*f by omega
 unfold testOne at he
 unfold column height
 by_cases h0:bare w (m-e*j) j
 · simp only[if_pos h0] at he ⊢
   unfold localRank
   obtain⟨t,ht,hB⟩:=Flat.hotTest_sound ht
   simp only[Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
   obtain⟨⟨hy,hi,hv⟩,hs⟩:=he
   have hc':a+w-Y₀≤Flat.localCap B 4 a w Y₀ (m-e*j):=
    Nat.sub_le_sub_left (min_le_left ..) _
   have hb':H∈frame k B 4 4 4 l:=
    joint_box.mpr ⟨(joint_box.mp hH).1,hu.le,(index_caps H).1.trans hu.le,
     (index_caps H).2.trans hu.le,(joint_box.mp hH).2.2.2.2⟩
   have hl':stock k a w z p (a+w-Y₀) d N ≤
     frame k a w w w (Flat.localCap B 4 a w Y₀ (m-e*j)):=by
    intro P hP
    obtain⟨h₁,h₂,_,_,h₅⟩:=joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h₁,h₂,(index_caps P).1.trans h₂,(index_caps P).2.trans h₂,h₅.trans hc'⟩
   have hx:=modTest_boundC hb' hb hw hw hw (hl.trans hc') hp hB
    (show m-e*j-j≤t by omega) _ hl'
   apply Nat.le_of_add_le_add_right
   refine hx.trans ?_
   unfold Flat.localCap
   rw[show a+w-Flat.localTrim B 4 a w Y₀ (m-e*j)-l =
     a-B+(w-4)-(Flat.localTrim B 4 a w Y₀ (m-e*j)+l-(B+4)) by omega]
   exact Flat.step_sound (Flat.plain_of hi) (Flat.plain_of hv) hs
 simp only[if_neg h0] at he ⊢
 unfold localRank
 obtain⟨t,hm,hB⟩:=hotTest_sound hc
 simp only[clipped,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨⟨⟨⟨hy,hs⟩,hi⟩,hv⟩,he⟩:=he
 have hc':a+w-Y₀≤a+w-trim B a w z p Y₀ r (m-e*j) j:=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':stock k a w z p (a+w-Y₀) d N ≤
   frame k a w z p (a+w-trim B a w z p Y₀ r (m-e*j) j):=by
  intro P hP
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=joint_box.mp (stock_le hP)
  exact joint_box.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans hc'⟩
 have hx:=modTest_boundC hH hb hw hz hr (hl.trans hc') hp hB
  (show m-e*j-j≤t by omega) _ hl'
 apply Nat.le_of_add_le_add_right
 refine hx.trans ?_
 rw[show a+w-trim B a w z p Y₀ r (m-e*j) j-l =
  a-B+(w-4)-(trim B a w z p Y₀ r (m-e*j) j+l-(B+4)) by omega]
 exact rebate_sound hs (fit_sound hi) (fit_sound hv) he
theorem local_fee[CharP k 2130706433](hH:H∈frame k B 4 1 r l)
  (hu:Raw.index H=4)(h:meter B rare a w z p Y₀ l r m e n f=true)
  (hp:Precision α β H j)(hj:j≤(B+4))(d N:ℕ):
  let x:=extra a w z p Y₀ l r (m-e*j) j
  finrank k ((stock k a w z p (a+w-Y₀) d N).map
   (modTestC H α β (a+x-B) (w-4) (column w (z-1) (m-e*j) j)
    (column w (p-r) (m-e*j) j) (height B (a+x) w z p (Y₀+x) r (m-e*j) j-l) (m-e*j))) +
    coupon B rare j*f≤n:=by
 let x:=extra a w z p Y₀ l r (m-e*j) j
 have hc:checkAt B rare (a+x) w z p (Y₀+x) l r m e n f j=true:=
  by unfold meter at h;have h₀:=Flat.checked h (by omega:j<(B+5));exact h₀
 have he:=local_fee_at hH hu hc hp hj d N
 have hi:stock k a w z p (a+w-Y₀) d N≤ stock k (a+x) w z p (a+x+w-(Y₀+x)) d N:=by
  intro F hF
  refine stock_mem.mpr fun u hu=> ?_
  obtain⟨ht,hh⟩:=stock_mem.mp hF u hu
  obtain⟨h₀,h₁,h₂,h₃,h₄⟩:=tile.mp ht
  exact⟨tile.mpr ⟨h₀.trans (Nat.le_add_right ..),h₁,h₂,h₃,by omega⟩,hh⟩
 unfold localRank at he
 exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hi)) _) he
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ} [CharP k 2130706433]
theorem level_credit(hc:Fintype.card ι=262144)
  (hs:160*(∑i,μ i)≤need B+241*(j-131071*B))(l r:ℕ):
  credit B true l r j≤ ∑i,coupon B true (μ i):=by
 have h (i:ι):160*(B+4)≤160*μ i+coupon B true (μ i):=by
  change 160*(B+4)≤160*μ i+160*(B+4-μ i)
  omega
 have hh:=sum_le_sum (s:=univ) fun i _=>h i
 simp only[sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←mul_sum] at hh
 change 160*(B+4)*262144-need B-241*(j-131071*B)≤_
 omega
theorem nine_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)
  (hd:x.degree=9)(hw:x 0<7)(l r:ℕ):
  credit 9 false l r (altitude 131071 H)≤ ∑i,coupon 9 false (μ i):=by
 change 262144-1*(altitude 131071 H-1179639)≤ ∑i,(7-μ i)
 have:=crest_bound hi hc hp hx ht hw 131071
 omega
theorem nine_peak(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=9)(hu:Raw.index H=4)(hs:13≤topSlope H)(l r:ℕ):
  credit 9 false l r (altitude 131071 H)≤ ∑i,coupon 9 false (μ i):=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=hs.trans_eq ht.symm
 have hd:=deg_eq x
 rw[slope_eq] at hz
 rw[ord_eq] at hw
 exact nine_credit hi hc hp hx ht (by omega) (by omega) l r
/-- A top-slope coefficient supplies one nonzero polynomial. At each pin where
its coefficient survives, the local precision is at most the exponent of X₀. -/
theorem peak_savings{M v:ℕ}
  (hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)
  (hm:x 0+v≤M):
  262144*v+131071*x.degree*v≤(∑i,(M-μ i))+altitude 131071 H*v:=by
 let p:=fun i=>if x 0<μ i then 1 else (0:ℕ)
 have hv (i:ι):v≤(M-μ i)+p i*v:=by unfold p;split<;>simp only[one_mul,zero_mul]<;>omega
 have hh:=sum_le_sum (s:=univ) fun i _=>hv i
 simp only[sum_const,card_univ,hc,smul_eq_mul,sum_add_distrib,←sum_mul] at hh
 have hr:=roots_bound (J:=univ) (μ:=p) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold p
  split
  · rw[pow_one];exact peak_zero (hp i).divides hx ht ‹_›
  rw[pow_zero];exact one_dvd _)
 have hh':=Raw.ceiling 131071 H x hx
 have hu:(∑i,p i)+131071*x.degree≤altitude 131071 H:=by omega
 have hz:=Nat.mul_le_mul_right v hu
 rw[Nat.add_mul] at hz
 omega
theorem crest_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=topSlope H)
  (hd:x.degree=9∧x 0≤6∨x.degree=10∧x 0≤7)
  (l r:ℕ)(hl:l<14):
  credit 10 false l r (altitude 131071 H)≤ ∑i,coupon 10 false (μ i):=by
 rw[credit,show base 10 false l=262142 by simp[base,show ¬14≤l by omega]]
 change 262142-2*(altitude 131071 H-1310710)≤ ∑i,(8-μ i)
 rcases hd with ⟨hd,hw⟩|⟨hd,hw⟩
 · have:=peak_savings (M:=8) (v:=2) hi hc hp hx ht (by omega)
   omega
 have:=crest_bound hi hc hp hx ht (by omega:x 0<8) 131071
 omega
theorem slope_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=10)(hu:Raw.index H=4)(hs:13≤topSlope H)(r:ℕ):
  credit 10 false (topSlope H) r (altitude 131071 H)≤ ∑i,coupon 10 false (μ i):=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 have hd:=deg_eq x
 rw[slope_eq] at hz
 rw[ord_eq] at hw
 by_cases hl:14≤topSlope H
 · rw[credit,show base 10 false (topSlope H)=524288 by simp[base,hl]]
   change 524288-2*(altitude 131071 H-1310710)≤ ∑i,(8-μ i)
   have:=peak_savings (M:=8) (v:=2) hi hc hp hx ht (by omega)
   omega
 exact crest_credit hi hc hp hx ht (by omega) _ r (by omega)
theorem eleven_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=11)(hu:Raw.index H=4)(hl:altitude 131071 H≤1505000)(r:ℕ):
  credit 11 false (topSlope H) r (altitude 131071 H)≤ ∑i,coupon 11 false (μ i):=by
 by_cases hs:14≤topSlope H
 · rw[credit,show base 11 false (topSlope H)=262144 by simp[base,hs]]
   change 262144-1*(altitude 131071 H-1441781)≤ ∑i,(9-μ i)
   have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
   obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight slope y)
   have ht:Finsupp.weight slope x=topSlope H:=he.symm
   have ha:x.degree≤H.totalDegree:=le_totalDegree hx
   have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
   have hz:=ht
   have hd:=deg_eq x
   rw[slope_eq] at hz
   rw[ord_eq] at hw
   by_cases hd':x.degree=11
   · have:=crest_bound hi hc hp hx ht (by omega:x 0<9) 131071
     omega
   have:=peak_savings (M:=9) (v:=3) hi hc hp hx ht (by omega)
   omega
 simp[credit,base,hs]
theorem third_credit(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hb:H.totalDegree=11)(hu:Raw.index H=3)(hl:altitude 131071 H≤1459781)
  (hs:14≤topSlope H):244144≤ ∑i,(9-μ i):=by
 have hn:H≠0:=by intro h;rw[h,totalDegree_zero] at hb;omega
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight slope y)
 have ht:Finsupp.weight slope x=topSlope H:=he.symm
 have ha:x.degree≤H.totalDegree:=le_totalDegree hx
 have hw:ord x≤Raw.index H:=Finset.le_sup (f:=fun x:Shape=>ord x) hx
 have hz:=ht
 have hd:=deg_eq x
 rw[slope_eq] at hz
 rw[ord_eq] at hw
 have:=crest_bound hi hc hp hx ht (by omega:x 0<9) 131071
 omega
theorem cap_four(hu:Raw.index H=4):Clipped.endWeight H≤1:=by
 refine Finset.sup_le fun x hx=> ?_
 have hh:Contact.ord x≤4:=(show Contact.ord x≤Raw.index H from
  Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
 rw[Clipped.tag_eq]
 rw[ord_eq] at hh
 omega
theorem topPair_cases(hu:Raw.index H=4)(htop:Clipped.endWeight H=1):
  DoubleCut.topPair H=1∨DoubleCut.topPair H=2:=by
 have hlo:1≤DoubleCut.topPair H:=by
  rw[←htop]
  refine Finset.sup_le fun x hx=> ?_
  have hj:Finsupp.weight DoubleCut.tag x≤DoubleCut.topPair H:=
   Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hx
  rw[Clipped.tag_eq]
  rw[DoubleCut.tag_eq] at hj
  omega
 have hhi:DoubleCut.topPair H≤2:=by
  refine Finset.sup_le fun x hx=> ?_
  have hh:Contact.ord x≤4:=(show Contact.ord x≤Raw.index H from
   Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
  rw[DoubleCut.tag_eq]
  rw[ord_eq] at hh
  omega
 omega
def advantage(B:ℕ)(a w z p y l r N i δ:ℕ):=
 δ+volume (a-B) (w-4) (z-1) (p-r) (a+w-y-l) 131071 (N-i) <
  volume a w z p (a+w-y) 131071 N
def ticket(B:ℕ)(rare:Bool)(a w z p y l r m e U f i δ:ℕ):=
 meter B rare a w z p y l r m e U f && decide (
  262144*U≤δ+base B rare l*f)
theorem separate(hh:Raw.Atom R H)(hi:Function.Injective pin)
  (hp:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hb:H.totalDegree=B)(hu:Raw.index H=4)(ht:Clipped.endWeight H=1)
  (hr:DoubleCut.topPair H=r)(hs:topSlope H=l)
  (hP:credit B rare l r (altitude 131071 H)≤ ∑i,coupon B rare (μ i))
  (hm:ticket B rare a w z p Y₀ l r m e n f (altitude 131071 H) δ=true)
  (hg:advantage B a w z p Y₀ l r q (altitude 131071 H) (tariff B rare f (altitude 131071 H) δ)):
  ∃F∈physical k a w w 131071 q,¬H∣F∧congruent pin msg (fun i=>m-e*μ i) H F:=by
 have hf:H∈frame k B 4 1 r l:=
  joint_box.mpr ⟨hb.le,hu.le,ht.le,hr.le,hs.le⟩
 rw[ticket,Bool.and_eq_true,decide_eq_true_eq] at hm
 have h₀:volume a w z p (a+w-Y₀) 131071 q≤tariff B rare f (altitude 131071 H) δ +
   finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q):=by
  let col₁ i:=column w (z-1) (m-e*μ i) (μ i)
  let col₂ i:=column w (p-r) (m-e*μ i) (μ i)
  let dx i:=extra a w z p Y₀ l r (m-e*μ i) (μ i)
  let col₃ i:=height B (a+dx i) w z p (Y₀+dx i) r (m-e*μ i) (μ i)-l
  let g (i:ι):=modTestC H (pin i) (msg i) (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
  let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
   (a+dx i-B) (w-4) (col₁ i) (col₂ i) (col₃ i) (m-e*μ i)
  let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
  let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
  let S:=stock k a w z p (a+w-Y₀) 131071 q
  have ha:=simultaneous (V:=stock k a w z p (a+w-Y₀) 131071 q)
   (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q) (P:=T) g (by
    intro F hF ha
    refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
    obtain⟨G,_,hg⟩:=modTest_zeroC.mp (ha i)
    exact⟨G,hg⟩)
  rw[stock_dim] at ha
  refine ha.trans (Nat.add_le_add_right ?_ _)
  have hlocal:(∑i,finrank k (S.map (g i)))+(∑i,coupon B rare (μ i))*f≤262144*n:=by
   rw[sum_mul,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
   refine sum_le_sum fun i _=>local_fee hf hu hm.1 (hp i) ?_ 131071 q
   have:=contact_bound hh (hp i).divides
   omega
  have hsum:=Nat.mul_le_mul_right f hP
  have hnum:=hm.2
  change (∑i,finrank k (S.map (g i)))≤tariff B rare f (altitude 131071 H) δ
  have hbase:base B rare l≤credit B rare l r (altitude 131071 H) +
    rate B rare*(altitude 131071 H-131071*B):=by unfold credit;omega
  have hfee:=Nat.mul_le_mul_right f hbase
  rw[Nat.add_mul,show rate B rare*(altitude 131071 H-131071*B)*f =
   rate B rare*f*(altitude 131071 H-131071*B) by ring] at hfee
  unfold tariff
  omega
 by_contra! h
 have he:reserveC pin msg (fun i=>m-e*μ i) H a w z p (a+w-Y₀) 131071 q ≤
   multipleC H a w z p (a+w-Y₀) 1 r l 131071 q:=by
  intro F hF
  obtain⟨hS,hc⟩:=in_reserveC.mp hF
  apply factor_physicalC (.inl ht) (.inl hr) (.inl hs) hS
  by_contra hn
  exact h F (stock_full hS) hn hc
 have h₁:=(Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
 rw[hb,hu] at h₁
 exact(show ¬ volume a w z p (a+w-Y₀) 131071 q≤_ from Nat.not_le.mpr hg)
  (h₀.trans (Nat.add_le_add_left h₁ _))
def shapeTest(a w z p l:ℕ):=
 modelTest a w z p && checksFit a w z p (a+w-l) 0
theorem columns(ha:131071*a≤n)(hb:shapeTest a w z p l=true):
  volume a w z p l 131071 n+131071*valueDegree a w z p l =
  n*valueCount a w z p l:=by
 rw[shapeTest,Bool.and_eq_true] at hb
 have hf:=(fit_sound hb.2).toFit
 have hm:=modelTest_sound hb.1
 rw[valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
 have he:=sum_congr (s₁:=tiles a w z p l) (s₂:=tiles a w z p l) rfl
  (f:=fun x:Shape=>n-131071*x.degree+131071*x.degree) (g:=fun _=>n)
  (fun x hx=>Nat.sub_add_cancel ((Nat.mul_le_mul_left 131071 (tile.mp hx).1).trans ha))
 rw[he,sum_const,smul_eq_mul,mul_comm]
def volumeTest(B:ℕ)(a w z p y l r N i δ:ℕ):=
 let L:=a+w-y
 shapeTest a w z p L && shapeTest (a-B) (w-4) (z-1) (p-r) (L-l) &&
 decide (131071*a≤N∧131071*(a-B)≤N-i ∧
  δ+(N-i)*valueCount (a-B) (w-4) (z-1) (p-r) (L-l)+131071*valueDegree a w z p L <
  N*valueCount a w z p L+131071*valueDegree (a-B) (w-4) (z-1) (p-r) (L-l))
theorem volume_sound(h:volumeTest B a w z p Y₀ l r n i δ=true):
  advantage B a w z p Y₀ l r n i δ:=by
 simp only[volumeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hg⟩,ha,hb,h⟩:=h
 have h₁:=columns ha hf
 have h₂:=columns hb hg
 unfold advantage
 omega
end Aster71.Bevel.Four
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m:ℕ}
abbrev Biv(k:Type) [Field k]:=Polynomial (Polynomial k)
variable{P:Biv k}{t:Polynomial k}
def res(P:Biv k)(b:ℕ):=resultant P (derivative P) b (b-1)
theorem move(hP:P.natDegree=b)(t:Polynomial k):
  res (taylor t P) b=res P b:=by
 let ι:=algebraMap (Polynomial k) (FractionRing (Polynomial k))
 have hi:Function.Injective ι:=IsFractionRing.injective _ _
 apply hi
 unfold res
 rw[←resultant_map_map,←resultant_map_map,←derivative_map,←derivative_map,map_taylor,←taylor_derivative]
 have hdeg:(P.map ι).natDegree=b:=(natDegree_map_eq_of_injective hi _).trans hP
 have he:=Aster71.Pool.resultant_shift (P.map ι)
  (show(derivative (P.map ι)).natDegree≤b-1 by
   simpa only[hdeg] using natDegree_derivative_le (P.map ι)) (ι t)
 rwa[hdeg] at he
theorem det_dvd{A:Matrix (Fin n) (Fin n) (Polynomial k)}(r c:Fin n→ℕ)
  (hw:∀i j,t^(r i-c j)∣A i j)
  (hh:e+∑j,c j≤ ∑i,r i):t^e∣A.det:=by
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 have h:e≤ ∑j,(r (σ j)-c j):=by
  have hsum:(∑j,r (σ j))≤(∑j,(r (σ j)-c j)) + ∑j,c j:=by
   rw[←sum_add_distrib]
   exact sum_le_sum fun _ _=>by omega
  rw[Equiv.sum_comp σ r] at hsum
  omega
 refine(pow_dvd_pow _ h).trans ?_
 rw[←prod_pow_eq_pow_sum]
 exact prod_dvd_prod_of_dvd _ _ (fun _ _=>hw _ _)
theorem det_high{A:Matrix (Fin n) (Fin n) (Polynomial k)}(r c:Fin n→ℕ)
  (hw:∀i j,A i j≠0→(A i j).natDegree+r i≤c j)
  (hh: ∑j,c j≤e+∑i,r i):A.det.natDegree≤e:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 by_cases hz: ∏j,A (σ j) j=0
 · simp[hz]
 refine(natDegree_mul_le ..).trans ?_
 rw[natDegree_intCast,zero_add]
 apply(natDegree_prod_le _ _).trans
 have hs:=sum_le_sum (s:=univ) (fun j hj=>hw (σ j) j (fun h=>hz (prod_eq_zero hj h)))
 rw[sum_add_distrib,Equiv.sum_comp σ r] at hs
 omega
def top(P:Biv k)(z:ℕ):=
 ∀i,P.coeff i≠0→(P.coeff i).natDegree+131071*i≤z
def fee(b z:ℕ):=(b+(b-1))*z-131071*(b*b)
theorem res_high (hp : top P z) (hb : 0<b) (hu : b≤8) (hz : 131071*b ≤ z) :
    (res P b).natDegree ≤ fee b z := by
  let r (i : Fin (b+(b-1))) := 131071*i.val
  let c (j : Fin (b+(b-1))) : ℕ := j.addCases
    (fun x : Fin b => z-131071+131071*x.val) (fun x : Fin (b-1) => z+131071*x.val)
  apply det_high r c
  · intro i j
    unfold sylvester r c
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj =>
        rw [coeff_derivative]
        intro hn
        have he := hp _ (left_ne_zero_of_mul hn)
        refine (Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
        rw [←Nat.cast_succ,natDegree_natCast,add_zero]
        have := hj.1
        omega
      exact fun hn => (hn rfl).elim
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        intro hn
        have he := hp _ hn
        have := hj.1
        omega
      exact fun hn => (hn rfl).elim
  unfold c r
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,Fin.coe_castAdd,Fin.val_natAdd,
    Nat.mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold fee
  interval_cases b <;> simp only [Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul] <;> omega
def lower(t:Polynomial k)(P:Biv k)(b:ℕ)(w:List ℕ):=
 ∀i:ℕ,i≤b→t^(w.getD i 0)∣P.coeff i
def charge(b:ℕ)(c:List ℕ)(j:Fin (b+(b-1))):ℕ:=
 j.addCases (fun u:Fin b=>c.getD u.val 0)
  (fun u:Fin (b-1)=>c.getD (b+u.val) 0)
def valid(b e:ℕ)(w r c:List ℕ):=
 (e+∑j,charge b c j≤ ∑i:Fin (b+(b-1)),r.getD i.val 0) ∧
 (∀(i:Fin (b+(b-1)))(j:Fin b),j.val≤ i.val→i.val≤j.val+(b-1) →
  r.getD i.val 0≤c.getD j.val 0+w.getD (i.val-j.val+1) 0) ∧
 (∀(i:Fin (b+(b-1)))(j:Fin (b-1)),j.val≤ i.val→i.val≤j.val+b →
  r.getD i.val 0≤c.getD (b+j.val) 0+w.getD (i.val-j.val) 0)
instance (b e:ℕ) (w r c:List ℕ):Decidable (valid b e w r c):=by
 unfold valid
 infer_instance
theorem res_low{w r c:List ℕ}(hl:lower t P b w)(h:valid b e w r c):
  t^e∣res P b:=by
 apply det_dvd (fun i=>r.getD i.val 0) (charge b c) _ h.1
 intro i j
 unfold sylvester charge
 rw[Matrix.of_apply]
 induction j using Fin.addCases with
 | left j=>
  rw[Fin.addCases_left,Fin.addCases_left]
  split
  next hj=>
   rw[coeff_derivative]
   have hh:=h.2.1 i j hj.1 hj.2
   have:=j.isLt
   have:=hj.2
   exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le_iff_le_add'.mpr hh)).trans
    (hl _ (by omega))) _
  exact dvd_zero _
 | right j=>
  rw[Fin.addCases_right,Fin.addCases_right]
  split
  next hj=>
   have hh:=h.2.2 i j hj.1 hj.2
   have:=hj.2
   exact(pow_dvd_pow _ (Nat.sub_le_iff_le_add'.mpr hh)).trans (hl _ (by omega))
  exact dvd_zero _
end Scalar7109.Discs
end
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}
structure Gauge(k:Type) [Field k] where
 val:Polynomial k→ℤ
 mul:∀x y,x≠0→y≠0→val (x*y)=val x+val y
 sub:∀x y (b:ℤ),(x≠0→ b≤val x)→(y≠0→ b≤val y)→x-y≠0→ b≤val (x-y)
variable(g:Gauge k)(u:ℤ)
def low(P:Biv k)(b:ℤ):=
 ∀i,P.coeff i≠0→ b≤g.val (P.coeff i)+u*i
theorem first(h:P≠0):∃i,P.coeff i≠0 ∧
  ∀j,P.coeff j≠0→ g.val (P.coeff i)+u*i≤g.val (P.coeff j)+u*j ∧
   (g.val (P.coeff i)+u*i=g.val (P.coeff j)+u*j→i≤j):=by
 let f (i:ℕ):=g.val (P.coeff i)+u*i
 obtain⟨i,hi,he⟩:=exists_min_image P.support f (Polynomial.support_nonempty.mpr h)
 let A:=P.support.filter fun j=>f j=f i
 obtain⟨j,hj,hm⟩:=exists_min_image A id ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
 obtain⟨hj,eq⟩:=mem_filter.mp hj
 refine⟨j,mem_support_iff.mp hj,fun r hr=>⟨eq.trans_le (he _ (mem_support_iff.mpr hr)),?_⟩⟩
 intro hx
 exact hm _ (mem_filter.mpr ⟨mem_support_iff.mpr hr,hx.symm.trans eq⟩)
theorem split_low{b:ℤ}(h:low g u (P*Q) b)
  (i j:ℕ)(hi:P.coeff i≠0)(hj:Q.coeff j≠0):
  b≤g.val (P.coeff i)+u*i+(g.val (Q.coeff j)+u*j):=by
 obtain⟨a,ha,hm⟩:=first g u (show P≠0 by intro he;rw[he,coeff_zero] at hi;contradiction)
 obtain⟨c,hc,hn⟩:=first g u (show Q≠0 by intro he;rw[he,coeff_zero] at hj;contradiction)
 apply le_trans _ (add_le_add (hm _ hi).1 (hn _ hj).1)
 by_contra! hsmall
 let f (p:ℕ×ℕ):=P.coeff p.1*Q.coeff p.2
 let M:=g.val (P.coeff a*Q.coeff c)+1
 have hm':M=g.val (P.coeff a)+g.val (Q.coeff c)+1:=by unfold M;rw[g.mul _ _ ha hc]
 have key (s:Finset (ℕ×ℕ)) (hs:∀p∈s,p.1+p.2=a+c∧p≠(a,c)):
   ∀x:Polynomial k,(x≠0→M≤g.val x) →
   x-∑p∈s,f p≠0→M≤g.val (x-∑p∈s,f p):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert p s hp ih=>
   intro x hx
   rw[sum_insert hp,←sub_sub]
   apply ih (fun r hr=>hs r (mem_insert_of_mem hr))
   apply g.sub _ _ _ hx
   intro hne
   obtain⟨he,hd⟩:=hs p (mem_insert_self ..)
   have h₁:=left_ne_zero_of_mul hne
   have h₂:=right_ne_zero_of_mul hne
   obtain⟨h₃,h₄⟩:=hm p.1 h₁
   obtain⟨h₅,h₆⟩:=hn p.2 h₂
   have he':u*(p.1:ℤ)+u*p.2=u*(a:ℤ)+u*c:=by
    rw[←mul_add,←mul_add,←Nat.cast_add,←Nat.cast_add,he]
   unfold f
   rw[g.mul _ _ h₁ h₂]
   by_contra! hh
   apply hd
   apply Prod.ext<;>simp only<;>omega
 have hh:(P*Q).coeff (a+c)≠0→M≤g.val ((P*Q).coeff (a+c)):=by
  intro hh
  have he:=h _ hh
  rw[Nat.cast_add,mul_add] at he
  omega
 have hmem:(a,c)∈antidiagonal (a+c):=by simp
 have he:=key ((antidiagonal (a+c)).erase (a,c)) (fun p hp=>
  ⟨mem_antidiagonal.mp (mem_erase.mp hp).2,(mem_erase.mp hp).1⟩) _ hh
 rw[coeff_mul,←add_sum_erase _ _ hmem,add_sub_cancel_right] at he
 have hh':g.val (P.coeff a*Q.coeff c)+1≤g.val (P.coeff a*Q.coeff c):=he (mul_ne_zero ha hc)
 omega
def highGauge(k:Type)[Field k]:Gauge k where
 val x:= -(x.natDegree:ℤ)
 mul x y hx hy:=by rw[natDegree_mul hx hy];omega
 sub x y b hx hy h:=by
  by_cases hx':x=0
  · subst x
    rw[zero_sub,natDegree_neg]
    exact hy (by simpa using h)
  by_cases hy':y=0
  · subst y
    rw[sub_zero]
    exact hx hx'
  have:=natDegree_sub_le x y
  specialize hx hx'
  specialize hy hy'
  omega
def localGauge(α:k)(v:ℕ):Gauge k where
 val x:= ↑(v*rootMultiplicity α x)
 mul x y hx hy:=by rw[rootMultiplicity_mul (mul_ne_zero hx hy),Nat.mul_add,Nat.cast_add]
 sub x y b hx hy h:=by
  by_cases hx':x=0
  · subst x
    have hy0:y≠0:=by simpa using h
    have hh:=(le_rootMultiplicity_iff h).mpr (dvd_sub (dvd_zero _) (pow_rootMultiplicity_dvd y α))
    exact(hy hy0).trans (by exact_mod_cast Nat.mul_le_mul_left v hh)
  by_cases hy':y=0
  · subst y
    rw[sub_zero]
    exact hx hx'
  have hl:min (rootMultiplicity α x) (rootMultiplicity α y)≤rootMultiplicity α (x-y):=
   (le_rootMultiplicity_iff h).mpr (dvd_sub ((le_rootMultiplicity_iff hx').mp (min_le_left ..))
    ((le_rootMultiplicity_iff hy').mp (min_le_right ..)))
  have hh:=Nat.mul_le_mul_left v hl
  rcases le_total (rootMultiplicity α x) (rootMultiplicity α y) with he|he
  · rw[min_eq_left he] at hh
    exact(hx hx').trans (by exact_mod_cast hh)
  rw[min_eq_right he] at hh
  specialize hx hx'
  specialize hy hy'
  omega
def weight(P:Biv k):=P.support.sup fun i=>(P.coeff i).natDegree+131071*i
theorem weight_le:weight P≤z↔top P z:=by
 simp only[weight,Finset.sup_le_iff,mem_support_iff,top]
theorem degree_le(h:P≠0):131071*P.natDegree≤weight P:=by
 have hh:=(weight_le.mp le_rfl:top P (weight P)) _ (show P.coeff P.natDegree≠0 by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr h)
 omega
theorem weight_mul(hp:P≠0)(hq:Q≠0):
  weight P+weight Q≤weight (P*Q):=by
 have h:low (highGauge k) (-131071) (P*Q) (-(weight (P*Q):ℤ)):=by
  intro i hi
  have:=(weight_le.mp le_rfl:top (P*Q) (weight (P*Q))) i hi
  simp only[highGauge]
  omega
 obtain⟨i,hi,he⟩:=P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
  (fun i=>(P.coeff i).natDegree+131071*i)
 obtain⟨j,hj,hf⟩:=Q.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hq)
  (fun i=>(Q.coeff i).natDegree+131071*i)
 have hs:=split_low _ _ h i j (mem_support_iff.mp hi) (mem_support_iff.mp hj)
 simp only[highGauge] at hs
 unfold weight at hs
 unfold weight
 rw[he,hf]
 omega
variable(K':Type)[Field K'][Algebra (Polynomial k) K'][IsFractionRing (Polynomial k) K']
local notation "φ" => algebraMap (Polynomial k) K'
theorem prim(hp:Irreducible P)(hd:0<P.natDegree):P.IsPrimitive:=by
 refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun x hx=> ?_
 obtain⟨a,ha⟩:=hx
 rcases hp.isUnit_or_isUnit ha with h|h
 · simpa using h.map (evalRingHom (0:Polynomial k))
 have h₁:=natDegree_mul_le (p:=C x) (q:=a)
 rw[←ha,natDegree_C,natDegree_eq_zero_of_isUnit h] at h₁
 omega
variable[CharP K' 2130706433]
include K' in
theorem disc_ne(hg:Irreducible G)(hd:0<G.natDegree)(hu:G.natDegree≤8):
  res G G.natDegree≠0:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hg hd).irreducible_iff_irreducible_map_fraction_map (K:=K')).mp hg
 have hc:=Aster71.Pool.derivative_regular hm (by rw[natDegree_map_eq_of_injective hi];omega)
 intro he
 have hx:=Aster71.Pool.resultant_long hm.ne_zero (natDegree_derivative_le _) hc
 rw[derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
 exact hx (by unfold res at he;rw[he,map_zero])
def tr(P:Biv k)(f:Polynomial k):Polynomial k:=
 P.coeff (P.natDegree-1)+(P.natDegree:Polynomial k)*P.leadingCoeff*f
theorem tr_eq(hd:0<P.natDegree)(f:Polynomial k):
  (taylor f P).coeff (P.natDegree-1)=tr P f:=by
 have hh:(hasseDeriv (P.natDegree-1) P).natDegree<2:=
  (natDegree_hasseDeriv_le ..).trans_lt (by omega)
 rw[taylor_coeff,eval_eq_sum_range' hh,Finset.sum_range_succ,Finset.sum_range_one]
 simp only[hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,pow_one,
  Nat.add_comm 1 (P.natDegree-1),Nat.sub_add_cancel hd,coeff_natDegree]
 unfold tr
 rw[←Nat.choose_symm (Nat.sub_le P.natDegree 1),Nat.sub_sub_self hd,Nat.choose_one_right]
theorem tr_deg(hp:P≠0)(hd:0<P.natDegree)(f:Polynomial k)(hf:f.natDegree≤131071):
  (tr P f).natDegree+131071*P.natDegree≤weight P+131071:=by
 have ht:top P (weight P):=weight_le.mp le_rfl
 have h₁:=ht _ (show P.coeff P.natDegree≠0 by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
 rw[coeff_natDegree] at h₁
 have h₂:(P.coeff (P.natDegree-1)).natDegree+131071*(P.natDegree-1)≤weight P:=by
  by_cases he:P.coeff (P.natDegree-1)=0
  · rw[he,natDegree_zero];omega
  exact ht _ he
 unfold tr
 refine le_trans (Nat.add_le_add_right (natDegree_add_le ..) _) ?_
 have h₃:=natDegree_mul_le (p:=(P.natDegree:Polynomial k)) (q:=P.leadingCoeff)
 rw[natDegree_natCast] at h₃
 have h₄:=natDegree_mul_le (p:=(P.natDegree:Polynomial k)*P.leadingCoeff) (q:=f)
 omega
theorem lead_deg(hp:P≠0):
  P.leadingCoeff.natDegree+131071*P.natDegree≤weight P:=by
 have ht:top P (weight P):=weight_le.mp le_rfl
 have h₁:=ht _ (show P.coeff P.natDegree≠0 by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
 rwa[coeff_natDegree] at h₁
def stamp(α:k)(P:Biv k):=rootMultiplicity α P.leadingCoeff
variable{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def Notes(pin msg:ι→k)(P:Biv k):Prop:=
 ∃f:Polynomial k,f.natDegree≤131071∧tr P f≠0 ∧
  178286≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)
theorem total{f:Polynomial k}(hi:Function.Injective pin)(hn:f≠0):
  (∑i,rootMultiplicity (pin i) f)≤f.natDegree:=
 Aster71.Contact.roots_bound hi hn (fun i _=>pow_rootMultiplicity_dvd f (pin i))
theorem receipt(hd:0<G.natDegree)(hn:tr G f≠0){b:ℕ}
  (hl:b≤ stamp α G+1)
  (hh:(Polynomial.X-C α)^b∣(taylor (C β) G).coeff (G.natDegree-1)):
  b≤rootMultiplicity α (tr G f)+(if f.eval α=β then 0 else 1:ℕ):=by
 rw[tr_eq hd] at hh
 let δ:ℕ:=if f.eval α=β then 1 else 0
 have hev:(Polynomial.X-C α)^δ∣f-C β:=by
  unfold δ
  split
  next h=>
   rw[pow_one,dvd_iff_isRoot]
   change eval α (f-C β)=0
   rw[eval_sub,eval_C,h,sub_self]
  rw[pow_zero];exact one_dvd _
 have hv:(Polynomial.X-C α)^(stamp α G+δ)∣tr G f-tr G (C β):=by
  rw[tr,tr,add_sub_add_left_eq_sub,←mul_sub,mul_assoc,pow_add]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_rootMultiplicity_dvd ..) hev) _
 have hs:=dvd_add ((pow_dvd_pow _ (min_le_right b _)).trans hv)
  ((pow_dvd_pow _ (min_le_left b (stamp α G+δ))).trans hh)
 rw[sub_add_cancel] at hs
 have ht:=(le_rootMultiplicity_iff hn).mpr hs
 unfold δ at ht
 split_ifs at ht ⊢<;>omega
def toll(α β:k)(G:Biv k)(f:Polynomial k):=
 rootMultiplicity α (tr G f)+(if f.eval α=β then 0 else 1:ℕ)
theorem toll_sum(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hg:G≠0)(hd:0<G.natDegree)(hf:f.natDegree≤131071)(hn:tr G f≠0)
  (hm:178286≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)):
  (∑i,toll (pin i) (msg i) G f)+131071*G.natDegree≤weight G+214929:=by
 have h₀:(∑i,if f.eval (pin i)=msg i then 0 else 1:ℕ) +
   (∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)=262144:=by
  rw[←sum_add_distrib]
  calc
   _= ∑_i:ι,(1:ℕ):=by refine sum_congr rfl fun i _=> ?_;split<;>rfl
   _=_:=by simp[hc]
 have he:=total hi hn
 have hh:=tr_deg hg hd f hf
 unfold toll
 rw[sum_add_distrib]
 omega
end Scalar7109.Discs
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
/-- Minimum order after translating the second variable by the received value. -/
def level(α β:k)(v:ℕ)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i}
theorem level_le(h:(taylor (C β) P).coeff i≠0)(α:k)(v:ℕ):
  level α β v P≤v*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=
 Nat.sInf_le ⟨i,h,rfl⟩
theorem attained(hp:P≠0)(α β:k)(v:ℕ):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   level α β v P=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=v*rootMultiplicity α ((taylor (C β) P).coeff i)+i})
 exact⟨_,_,hi,rfl⟩
theorem level_mul(hp:P≠0)(hq:Q≠0)(α β:k)(v:ℕ):
  level α β v (P*Q)≤level α β v P+level α β v Q:=by
 obtain⟨i,hi,he⟩:=attained hp α β v
 obtain⟨j,hj,hf⟩:=attained hq α β v
 have hl:low (localGauge α v) 1 (taylor (C β) P*taylor (C β) Q)
   (level α β v (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[localGauge,one_mul]
  exact_mod_cast level_le hb α v
 have hx:=split_low _ _ hl i j hi hj
 simp only[localGauge,one_mul] at hx
 omega
theorem level_cap(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  level α β 2 P≤P.natDegree:=by
 by_contra! h
 have hdv:C (Polynomial.X-C α)∣taylor (C β) P:=by
  apply(C_dvd_iff_dvd_coeff ..).mpr
  intro i
  by_cases he:(taylor (C β) P).coeff i=0
  · rw[he];exact dvd_zero _
  have hi:i≤P.natDegree:=by
   rw[←natDegree_taylor P (C β)]
   exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
  have hx:=level_le he α 2
  have he':=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rwa[pow_one] at he'
 obtain⟨R,hR⟩:=hdv
 have hx:C (Polynomial.X-C α)∣P:=by
  refine⟨taylor (-C β) R,?_⟩
  have ht:=congrArg (taylor (-C β)) hR
  rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
 rw[natDegree_X_sub_C] at hh
 omega
theorem level_shape(hp:P≠0)(α β:k):
  level α β 1 P≤level α β 2 P∧level α β 2 P≤2*level α β 1 P:=by
 obtain⟨i,hi,he⟩:=attained hp α β 1
 obtain⟨j,hj,hf⟩:=attained hp α β 2
 have:=level_le hi α 2
 have:=level_le hj α 1
 omega
theorem level_dvd(hh:h≤level α β 2 G)(hr:r≤level α β 1 G)
  (hi:b=0∨2*(b-1)+i<h∨b-1+i<r):
  (Polynomial.X-C α)^b∣(taylor (C β) G).coeff i:=by
 by_cases hx:(taylor (C β) G).coeff i=0
 · rw[hx];exact dvd_zero _
 have:=level_le hx α 2
 have:=level_le hx α 1
 exact(le_rootMultiplicity_iff hx).mp (by omega)
theorem max_toll(hd:0<G.natDegree)(hn:tr G f≠0)
  (hh:G.natDegree≤level α β 2 G):1≤toll α β G f:=
 receipt hd hn (Nat.succ_pos _) (level_dvd hh le_rfl (by omega))
theorem level_row{w R S:List ℕ}(hh:h≤level α β 2 G)(hr:r≤level α β 1 G)
  (hd:G.natDegree=d)(hn:res G G.natDegree≠0)
  (hw:∀i:Fin (d+1),let b:=w.getD i.val 0
     b=0∨2*(b-1)+i.val<h∨b-1+i.val<r)
  (hv:valid d b w R S):
  b≤rootMultiplicity α (res G G.natDegree):=by
 apply(le_rootMultiplicity_iff hn).mpr
 rw[hd,←move hd (C β)]
 exact res_low (fun i hi=>level_dvd hh hr (hw ⟨i,by omega⟩)) hv
/-- Each linear factor pays through its trace. Higher degree irreducible factors
also pay through the resultant with their derivative. -/
def effort(α β:k)(G:Biv k):=81*level α β 2 G+79*level α β 1 G
end Scalar7109.Discs
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem cost_1(hg:Irreducible G)(hd:G.natDegree=1)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤0+160*toll α β G f+0*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 omega
theorem cost_2(hg:Irreducible G)(hd:G.natDegree=2)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤160+2*toll α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,0]) (R:=[2,1,0]) (S:=[1,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   by_cases r1:1≤level α β 1 G
   · have hx:1≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[1,1,0]) (R:=[1,0,0]) (S:=[0,0,0]) h2 r1 hd hz
       Kq Kq
     omega
   omega
 omega
theorem cost_3(hg:Irreducible G)(hd:G.natDegree=3)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  3*effort α β G≤802+164*toll α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,0]) (R:=[4,3,2,1,0]) (S:=[2,1,0,1,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,1,0]) (R:=[2,1,1,0,0]) (S:=[1,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h2:2≤level α β 2 G
 · have xh:level α β 2 G=2:=by omega
   by_cases r2:2≤level α β 1 G
   · have hx:2≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,0,0]) (R:=[2,1,0,0,0]) (S:=[1,0,0,0,0]) h2 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem cost_4(hg:Irreducible G)(hd:G.natDegree=4)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤320+52*toll α β G f+27*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0]) (R:=[6,5,4,3,2,1,0]) (S:=[3,2,1,0,2,1,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,1,0]) (R:=[4,3,2,1,1,0,0]) (S:=[2,1,0,0,1,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,2,1,1,0]) (R:=[3,2,2,1,1,0,0]) (S:=[1,1,0,0,1,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,0,0]) (R:=[4,3,2,1,0,0,0]) (S:=[2,1,0,0,1,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,1,0,0]) (R:=[2,1,1,0,0,0,0]) (S:=[1,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem cost_5(hg:Irreducible G)(hd:G.natDegree=5)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  3*effort α β G≤1130+6*toll α β G f+79*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,0]) (R:=[8,7,6,5,4,3,2,1,0]) (S:=[4,3,2,1,0,3,2,1,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,1,0]) (R:=[6,5,4,3,2,1,1,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,2,1,1,0]) (R:=[4,3,3,2,2,1,1,0,0]) (S:=[2,1,1,0,0,1,1,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0,0]) (R:=[6,5,4,3,2,1,0,0,0]) (S:=[3,2,1,0,0,2,1,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,1,0,0]) (R:=[4,3,2,1,1,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,2,1,1,0,0]) (R:=[3,2,2,1,1,0,0,0,0]) (S:=[1,1,0,0,0,1,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0]) (S:=[2,1,0,0,0,1,0,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:3≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,1,1,0,0,0]) (R:=[2,1,1,0,0,0,0,0,0]) (S:=[1,0,0,0,0,0,0,0,0]) h3 r2 hd hz
       Kq Kq
     omega
   omega
 omega
theorem cost_6(hg:Irreducible G)(hd:G.natDegree=6)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤461+21*toll α β G f+20*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0]) (S:=[5,4,3,2,1,0,4,3,2,1,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,1,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,2,1,1,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0]) (S:=[3,2,1,1,0,0,2,1,1,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,3,2,2,1,1,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0]) (S:=[2,2,1,1,0,0,2,1,1,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0]) (S:=[4,3,2,1,0,0,3,2,1,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,1,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,2,1,1,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,1,1,0,0,0,1,1,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0]) (S:=[3,2,1,0,0,0,2,1,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,1,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   by_cases r2:2≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[2,2,1,1,0,0,0]) (R:=[3,2,2,1,1,0,0,0,0,0,0]) (S:=[1,1,0,0,0,0,1,0,0,0,0]) h4 r2 hd hz
       Kq Kq
     omega
   omega
 by_cases h3:3≤level α β 2 G
 · have xh:level α β 2 G=3:=by omega
   by_cases r3:3≤level α β 1 G
   · have hx:6≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,0,0,0,0]) (R:=[4,3,2,1,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,1,0,0,0,0]) h3 r3 hd hz
       Kq Kq
     omega
   omega
 omega
theorem cost_7(hg:Irreducible G)(hd:G.natDegree=7)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  13*effort α β G≤6722+0*toll α β G f+241*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[7,6,5,4,3,2,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[6,5,4,3,2,1,0,5,4,3,2,1,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,2,1,1,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,1,1,0,0,3,2,1,1,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,3,2,2,1,1,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,2,2,1,1,0,0,2,2,1,1,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[5,4,3,2,1,0,0,4,3,2,1,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,1,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,2,1,1,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,3,2,2,1,1,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[2,2,1,1,0,0,0,2,1,1,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,3,2,1,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,1,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,2,1,1,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,1,1,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,2,1,0,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:7≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,1,1,0,0,0,0]) (R:=[4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,0,0,0,0,0,1,0,0,0,0,0]) h4 r3 hd hz
       Kq Kq
     omega
   omega
 omega
theorem cost_8(hg:Irreducible G)(hd:G.natDegree=8)(hz:res G G.natDegree≠0)
  (hn:tr G f≠0)(α β:k):
  1*effort α β G≤578+1*toll α β G f+16*rootMultiplicity α (res G G.natDegree):=by
 have hc:=level_cap hg (by omega) α β
 obtain⟨hs,ht⟩:=level_shape hg.ne_zero α β
 have hp:=max_toll (α:=α) (β:=β) (by omega:0<G.natDegree) hn
 unfold effort
 by_cases h8:8≤level α β 2 G
 · have xh:level α β 2 G=8:=by omega
   by_cases r8:8≤level α β 1 G
   · have hx:56≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[8,7,6,5,4,3,2,1,0]) (R:=[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]) (S:=[7,6,5,4,3,2,1,0,6,5,4,3,2,1,0]) h8 r8 hd hz
       Kq Kq
     omega
   by_cases r7:7≤level α β 1 G
   · have hx:43≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[7,6,5,4,3,2,1,1,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,1,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h8 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:34≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,2,1,1,0]) (R:=[10,9,8,7,6,5,4,3,3,2,2,1,1,0,0]) (S:=[5,4,3,2,1,1,0,0,4,3,2,1,1,0,0]) h8 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:29≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,3,2,2,1,1,0]) (R:=[8,7,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[4,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:28≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,4,3,3,2,2,1,1,0]) (R:=[7,6,6,5,5,4,4,3,3,2,2,1,1,0,0]) (S:=[3,3,2,2,1,1,0,0,3,2,2,1,1,0,0]) h8 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h7:7≤level α β 2 G
 · have xh:level α β 2 G=7:=by omega
   by_cases r7:7≤level α β 1 G
   · have hx:42≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[7,6,5,4,3,2,1,0,0]) (R:=[12,11,10,9,8,7,6,5,4,3,2,1,0,0,0]) (S:=[6,5,4,3,2,1,0,0,5,4,3,2,1,0,0]) h7 r7 hd hz
       Kq Kq
     omega
   by_cases r6:6≤level α β 1 G
   · have hx:31≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,1,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,1,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h7 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:24≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,2,1,1,0,0]) (R:=[8,7,6,5,4,3,3,2,2,1,1,0,0,0,0]) (S:=[4,3,2,1,1,0,0,0,3,2,1,1,0,0,0]) h7 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,3,2,2,1,1,0,0]) (R:=[6,5,5,4,4,3,3,2,2,1,1,0,0,0,0]) (S:=[3,2,2,1,1,0,0,0,2,2,1,1,0,0,0]) h7 r4 hd hz
       Kq Kq
     omega
   omega
 by_cases h6:6≤level α β 2 G
 · have xh:level α β 2 G=6:=by omega
   by_cases r6:6≤level α β 1 G
   · have hx:30≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[6,5,4,3,2,1,0,0,0]) (R:=[10,9,8,7,6,5,4,3,2,1,0,0,0,0,0]) (S:=[5,4,3,2,1,0,0,0,4,3,2,1,0,0,0]) h6 r6 hd hz
       Kq Kq
     omega
   by_cases r5:5≤level α β 1 G
   · have hx:21≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,1,0,0,0]) (R:=[8,7,6,5,4,3,2,1,1,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h6 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:16≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,2,1,1,0,0,0]) (R:=[6,5,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[3,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:15≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,3,2,2,1,1,0,0,0]) (R:=[5,4,4,3,3,2,2,1,1,0,0,0,0,0,0]) (S:=[2,2,1,1,0,0,0,0,2,1,1,0,0,0,0]) h6 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h5:5≤level α β 2 G
 · have xh:level α β 2 G=5:=by omega
   by_cases r5:5≤level α β 1 G
   · have hx:20≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[5,4,3,2,1,0,0,0,0]) (R:=[8,7,6,5,4,3,2,1,0,0,0,0,0,0,0]) (S:=[4,3,2,1,0,0,0,0,3,2,1,0,0,0,0]) h5 r5 hd hz
       Kq Kq
     omega
   by_cases r4:4≤level α β 1 G
   · have hx:13≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,1,0,0,0,0]) (R:=[6,5,4,3,2,1,1,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h5 r4 hd hz
       Kq Kq
     omega
   by_cases r3:3≤level α β 1 G
   · have hx:10≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[3,2,2,1,1,0,0,0,0]) (R:=[4,3,3,2,2,1,1,0,0,0,0,0,0,0,0]) (S:=[2,1,1,0,0,0,0,0,1,1,0,0,0,0,0]) h5 r3 hd hz
       Kq Kq
     omega
   omega
 by_cases h4:4≤level α β 2 G
 · have xh:level α β 2 G=4:=by omega
   by_cases r4:4≤level α β 1 G
   · have hx:12≤rootMultiplicity α (res G G.natDegree):=
      level_row (w:=[4,3,2,1,0,0,0,0,0]) (R:=[6,5,4,3,2,1,0,0,0,0,0,0,0,0,0]) (S:=[3,2,1,0,0,0,0,0,2,1,0,0,0,0,0]) h4 r4 hd hz
       Kq Kq
     omega
   omega
 omega
end Scalar7109.Discs
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7109.Discs
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{n b e z m v i h r d:ℕ}
variable{P Q G E:Biv k}{t:Polynomial k}{α β:k}{f:Polynomial k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
theorem constant_effort(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0):
  (∑i,effort (pin i) (msg i) P)≤2800529*P.natDegree+241*weight P:=by
 have hh (i:ι):effort (pin i) (msg i) P ≤
   241*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=level_le ht (pin i) 1
  have h₂:=level_le ht (pin i) 2
  rw[hc] at h₁ h₂
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  unfold effort
  omega
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 have:=total hi (leadingCoeff_ne_zero.mpr hp)
 have:=lead_deg hp
 omega
variable(K':Type)[Field K'][Algebra (Polynomial k) K'][IsFractionRing (Polynomial k) K']
 [CharP K' 2130706433]
include K' in
theorem irreducible_effort(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hg:Irreducible G)(hu:G.natDegree≤8)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→Notes pin msg F):
  (∑i,effort (pin i) (msg i) G)≤2800529*G.natDegree+241*weight G:=by
 by_cases hz:G.natDegree=0
 · exact constant_effort hi hg.ne_zero hz
 have hd:0<G.natDegree:=by omega
 have hv:=disc_ne K' hg hd hu
 obtain⟨f,hf,ht,hm⟩:=hn G hg.ne_zero hd hu
 have h₁:=toll_sum hi hc hg.ne_zero hd hf ht hm
 have h₂:=(total hi hv).trans (res_high (weight_le.mp le_rfl:top G (weight G)) hd hu
  (degree_le hg.ne_zero))
 have h₃:=degree_le hg.ne_zero
 have cases:G.natDegree=1∨G.natDegree=2∨G.natDegree=3∨G.natDegree=4 ∨
   G.natDegree=5∨G.natDegree=6∨G.natDegree=7∨G.natDegree=8:=by omega
 rcases cases with h|h|h|h|h|h|h|h
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_1 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_2 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_3 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_4 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_5 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_6 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_7 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
 · have he:=sum_le_sum (s:=univ) fun i _=>cost_8 hg h hv ht (pin i) (msg i)
   simp only[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at he
   rw[h] at h₁ h₂ h₃ he ⊢
   norm_num[fee] at h₂
   omega
include K' in
theorem effort_bound(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:P≠0)(hu:P.natDegree≤8)
  (hn:∀F:Biv k,F≠0→0<F.natDegree→F.natDegree≤8→Notes pin msg F):
  (∑i,effort (pin i) (msg i) P)≤2800529*P.natDegree+241*weight P:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu'=>exact constant_effort hi hp (natDegree_eq_zero_of_isUnit hu')
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hu ⊢
  have h₁:=irreducible_effort K' hi hc hG (by omega) hn
  have h₂:=ih hP (by omega)
  have h₃:=weight_mul hG.ne_zero hP
  have h₄:(∑i,effort (pin i) (msg i) (G*P)) ≤
    (∑i,effort (pin i) (msg i) G)+(∑i,effort (pin i) (msg i) P):=by
   rw[←sum_add_distrib]
   refine sum_le_sum fun i _=> ?_
   have:=level_mul hG.ne_zero hP (pin i) (msg i) 1
   have:=level_mul hG.ne_zero hP (pin i) (msg i) 2
   unfold effort
   omega
  omega
end Scalar7109.Discs
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
abbrev Tri:=ℕ×ℕ×ℕ
def wt(x:Tri):=x.1+2*x.2.1+3*x.2.2
def size(x:Tri):=x.1+x.2.1+x.2.2
def expo(x:Tri)(i j r:ℕ):Tri:=
 (i+(x.2.1-j),j+(x.2.2-r),r)
def signBin(n i:ℕ):ℤ:=(-1)^i*n.choose i
def moment(x:Tri)(f:Tri→ℤ):ℤ:=
 ∑i∈range (x.1+1), ∑j∈range (x.2.1+1), ∑r∈range (x.2.2+1),
  signBin x.1 i*signBin x.2.1 j*signBin x.2.2 r*f (expo x i j r)
def restrict(m:ℕ)(g:ℕ→ℤ)(x:Tri):ℤ:=
 if wt x≤ m then g (x.1+8*x.2.1+32*x.2.2) else 0
def tripleList:List Tri:=[(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(1,3,0),(2,0,0),(2,0,1),(2,1,0),(2,1,1),(2,2,0),(3,0,0),(3,0,1),(3,1,0),(3,2,0),(4,0,0),(4,0,1),(4,1,0),(5,0,0),(5,1,0),(6,0,0),(7,0,0)]
theorem in_list{x:Tri}(hx:wt x≤7):x∈tripleList:=by
 rcases x with ⟨a,b,c⟩
 change a+2*b+3*c≤7 at hx
 have ha:a≤7:=by omega
 have hb:b≤3:=by omega
 have hc:c≤2:=by omega
 interval_cases a<;>interval_cases b<;>interval_cases c<;>first | decide | omega
def table:ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,(0,0,2),t=>if t=0 then 3 else if t=1 then 3 else if t=8 then 3 else if t=2 then 1 else if t=9 then 1 else if t=16 then 1 else 0
 | 6,0,(0,3,0),t=>if t=0 then 2 else if t=1 then 2 else if t=2 then 2 else if t=3 then 1 else 0
 | 6,0,(1,1,1),t=>if t=0 then 12 else if t=1 then 7 else if t=8 then 3 else if t=2 then 2 else if t=9 then 1 else 0
 | 6,0,(2,2,0),t=>if t=0 then 9 else if t=1 then 4 else if t=2 then 1 else 0
 | 6,0,(3,0,1),t=>if t=0 then 6 else if t=1 then 1 else if t=8 then 1 else 0
 | 6,0,(4,1,0),t=>if t=0 then 6 else if t=1 then 1 else 0
 | 6,0,(6,0,0),t=>if t=0 then 1 else 0
 | 6,1,(0,0,2),t=>if t=0 then -15 else if t=1 then -5 else if t=8 then -5 else if t=2 then -1 else if t=32 then -5 else if t=9 then -1 else if t=16 then -1 else if t=33 then -1 else if t=40 then -1 else 0
 | 6,1,(0,3,0),t=>if t=0 then -10 else if t=1 then -5 else if t=8 then -3 else if t=2 then -1 else if t=32 then -3 else if t=9 then -1 else if t=3 then 1 else if t=33 then -1 else if t=4 then 1 else 0
 | 6,1,(1,1,1),t=>if t=0 then -60 else if t=1 then -25 else if t=8 then -21 else if t=2 then -9 else if t=32 then -18 else if t=9 then -6 else if t=3 then -3 else if t=16 then -4 else if t=33 then -4 else if t=10 then -1 else if t=4 then -1 else if t=40 then -2 else 0
 | 6,1,(2,2,0),t=>if t=0 then -45 else if t=1 then -20 else if t=8 then -12 else if t=2 then -6 else if t=32 then -12 else if t=9 then -3 else if t=33 then -3 else if t=4 then 1 else 0
 | 6,1,(3,0,1),t=>if t=0 then -30 else if t=1 then -10 else if t=8 then -10 else if t=2 then -2 else if t=32 then -8 else if t=9 then -2 else if t=16 then -2 else if t=33 then -1 else if t=40 then -1 else 0
 | 6,1,(4,1,0),t=>if t=0 then -30 else if t=1 then -10 else if t=8 then -7 else if t=2 then -2 else if t=32 then -7 else if t=9 then -1 else if t=33 then -1 else 0
 | 6,1,(6,0,0),t=>if t=0 then -5 else if t=1 then -1 else if t=8 then -1 else if t=32 then -1 else 0
 | 6,6,(0,0,2),t=>if t=64 then 1 else 0
 | 6,6,(0,3,0),t=>if t=24 then -1 else 0
 | 6,6,(1,1,1),t=>if t=41 then -1 else 0
 | 6,6,(2,2,0),t=>if t=18 then 1 else 0
 | 6,6,(3,0,1),t=>if t=35 then 1 else 0
 | 6,6,(4,1,0),t=>if t=12 then -1 else 0
 | 6,6,(6,0,0),t=>if t=6 then 1 else 0
 | 7,0,(0,2,1),t=>if t=0 then 7 else if t=1 then 7 else if t=8 then 2 else if t=2 then 7 else if t=9 then 2 else if t=3 then 3 else if t=10 then 1 else 0
 | 7,0,(1,0,2),t=>if t=0 then 7 else if t=1 then 4 else if t=8 then 4 else if t=2 then 1 else if t=9 then 1 else if t=16 then 1 else 0
 | 7,0,(1,3,0),t=>if t=0 then 7 else if t=1 then 5 else if t=2 then 3 else if t=3 then 1 else 0
 | 7,0,(2,1,1),t=>if t=0 then 21 else if t=1 then 9 else if t=8 then 4 else if t=2 then 2 else if t=9 then 1 else 0
 | 7,0,(3,2,0),t=>if t=0 then 14 else if t=1 then 5 else if t=2 then 1 else 0
 | 7,0,(4,0,1),t=>if t=0 then 7 else if t=1 then 1 else if t=8 then 1 else 0
 | 7,0,(5,1,0),t=>if t=0 then 7 else if t=1 then 1 else 0
 | 7,0,(7,0,0),t=>if t=0 then 1 else 0
 | 7,1,(0,2,1),t=>if t=0 then -42 else if t=1 then -12 else if t=8 then -12 else if t=2 then 3 else if t=32 then -10 else if t=9 then -1 else if t=3 then 6 else if t=16 then -2 else if t=33 then -1 else if t=10 then 2 else if t=4 then 3 else if t=40 then -1 else if t=34 then 1 else if t=11 then 1 else 0
 | 7,1,(1,0,2),t=>if t=0 then -42 else if t=1 then -27 else if t=8 then -17 else if t=2 then -17 else if t=32 then -13 else if t=9 then -9 else if t=3 then -9 else if t=16 then -4 else if t=33 then -6 else if t=10 then -4 else if t=4 then -3 else if t=40 then -2 else if t=17 then -1 else if t=34 then -2 else if t=11 then -1 else 0
 | 7,1,(1,3,0),t=>if t=0 then -42 else if t=1 then -32 else if t=8 then -12 else if t=2 then -17 else if t=32 then -12 else if t=9 then -7 else if t=3 then -6 else if t=33 then -7 else if t=10 then -2 else if t=4 then -1 else if t=34 then -2 else 0
 | 7,1,(2,1,1),t=>if t=0 then -126 else if t=1 then -36 else if t=8 then -36 else if t=2 then -1 else if t=32 then -28 else if t=9 then -5 else if t=3 then 6 else if t=16 then -6 else if t=33 then -2 else if t=10 then 2 else if t=4 then 3 else if t=40 then -3 else if t=34 then 2 else if t=11 then 1 else 0
 | 7,1,(3,2,0),t=>if t=0 then -84 else if t=1 then -39 else if t=8 then -19 else if t=2 then -14 else if t=32 then -19 else if t=9 then -6 else if t=3 then -3 else if t=33 then -6 else if t=10 then -1 else if t=34 then -1 else 0
 | 7,1,(4,0,1),t=>if t=0 then -42 else if t=1 then -12 else if t=8 then -12 else if t=2 then -2 else if t=32 then -9 else if t=9 then -2 else if t=16 then -2 else if t=33 then -1 else if t=40 then -1 else 0
 | 7,1,(5,1,0),t=>if t=0 then -42 else if t=1 then -12 else if t=8 then -8 else if t=2 then -2 else if t=32 then -8 else if t=9 then -1 else if t=33 then -1 else 0
 | 7,1,(7,0,0),t=>if t=0 then -6 else if t=1 then -1 else if t=8 then -1 else if t=32 then -1 else 0
 | 7,2,(0,2,1),t=>if t=0 then 14 else if t=8 then 5 else if t=2 then -5 else if t=32 then 5 else if t=9 then -1 else if t=3 then -5 else if t=16 then 2 else if t=33 then -1 else if t=10 then -2 else if t=4 then -3 else if t=40 then 2 else if t=34 then -2 else if t=11 then -1 else if t=5 then -1 else if t=64 then 2 else if t=24 then 1 else if t=35 then -1 else 0
 | 7,2,(1,0,2),t=>if t=0 then 21 else if t=1 then 15 else if t=8 then 10 else if t=2 then 10 else if t=32 then 10 else if t=9 then 6 else if t=3 then 6 else if t=16 then 3 else if t=33 then 6 else if t=10 then 3 else if t=4 then 3 else if t=40 then 3 else if t=17 then 1 else if t=34 then 3 else if t=11 then 1 else if t=5 then 1 else if t=64 then 3 else if t=41 then 1 else if t=35 then 1 else 0
 | 7,2,(1,3,0),t=>if t=0 then 42 else if t=1 then 10 else if t=8 then 15 else if t=2 then -5 else if t=32 then 15 else if t=9 then 1 else if t=3 then -9 else if t=16 then 4 else if t=33 then 1 else if t=10 then -3 else if t=4 then -7 else if t=40 then 4 else if t=34 then -3 else if t=11 then -2 else if t=5 then -3 else if t=64 then 4 else if t=35 then -2 else 0
 | 7,2,(2,1,1),t=>if t=0 then 112 else if t=1 then 60 else if t=8 then 50 else if t=2 then 30 else if t=32 then 46 else if t=9 then 22 else if t=3 then 14 else if t=16 then 16 else if t=33 then 19 else if t=10 then 8 else if t=4 then 6 else if t=40 then 13 else if t=17 then 4 else if t=34 then 6 else if t=11 then 2 else if t=5 then 2 else if t=64 then 10 else if t=24 then 2 else if t=41 then 2 else if t=35 then 1 else 0
 | 7,2,(3,2,0),t=>if t=0 then 126 else if t=1 then 45 else if t=8 then 45 else if t=2 then 5 else if t=32 then 45 else if t=9 then 9 else if t=3 then -9 else if t=16 then 10 else if t=33 then 9 else if t=10 then -3 else if t=4 then -9 else if t=40 then 10 else if t=34 then -3 else if t=11 then -3 else if t=5 then -4 else if t=64 then 10 else if t=35 then -3 else 0
 | 7,2,(4,0,1),t=>if t=0 then 56 else if t=1 then 30 else if t=8 then 25 else if t=2 then 15 else if t=32 then 22 else if t=9 then 11 else if t=3 then 7 else if t=16 then 8 else if t=33 then 9 else if t=10 then 4 else if t=4 then 3 else if t=40 then 6 else if t=17 then 2 else if t=34 then 3 else if t=11 then 1 else if t=5 then 1 else if t=64 then 4 else if t=24 then 1 else if t=41 then 1 else if t=35 then 1 else 0
 | 7,2,(5,1,0),t=>if t=0 then 84 else if t=1 then 30 else if t=8 then 29 else if t=2 then 5 else if t=32 then 29 else if t=9 then 6 else if t=3 then -3 else if t=16 then 6 else if t=33 then 6 else if t=10 then -1 else if t=4 then -3 else if t=40 then 6 else if t=34 then -1 else if t=11 then -1 else if t=5 then -1 else if t=64 then 6 else if t=35 then -1 else 0
 | 7,2,(7,0,0),t=>if t=0 then 15 else if t=1 then 5 else if t=8 then 5 else if t=2 then 1 else if t=32 then 5 else if t=9 then 1 else if t=16 then 1 else if t=33 then 1 else if t=40 then 1 else if t=64 then 1 else 0
 | 7,7,(0,2,1),t=>if t=48 then -1 else 0
 | 7,7,(1,0,2),t=>if t=65 then -1 else 0
 | 7,7,(1,3,0),t=>if t=25 then 1 else 0
 | 7,7,(2,1,1),t=>if t=42 then 1 else 0
 | 7,7,(3,2,0),t=>if t=19 then -1 else 0
 | 7,7,(4,0,1),t=>if t=36 then -1 else 0
 | 7,7,(5,1,0),t=>if t=13 then 1 else 0
 | 7,7,(7,0,0),t=>if t=7 then -1 else 0
 | _,_,_,_=>0
def stop(u k:ℕ):=min u (u-(u+2)/3+k)
def rules(u k:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k then
   decide (moment x (restrict (stop u k) (table u k v))=(if x=v then 1 else 0))
   else true
  else true
private theorem nz75:rules 6 0=true :=Kq
private theorem nz76:rules 6 1=true :=Kq
private theorem nz77:rules 6 6=true :=Kq
private theorem nz78:rules 7 0=true :=Kq
private theorem nz79:rules 7 1=true :=Kq
private theorem nz8a:rules 7 2=true :=Kq
private theorem nz8b:rules 7 7=true :=Kq
theorem recoverable{u k:ℕ}(hu:u=6∨u=7){v:Tri}(hv:wt v=u):
  ∃f:Tri→ℤ,(∀x,stop u k<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→moment x f=if x=v then 1 else 0):=by
 let r:=if k<(u+2)/3 then k else u
 have hh:rules u r=true:=by
  rcases hu with rfl|rfl
  · by_cases h:k<2
    · have hr:r=k:=if_pos h
      rw[hr]
      interval_cases k
      · exact nz75
      exact nz76
    · rw[show r=6 from if_neg h]
      exact nz77
  · by_cases h:k<3
    · have hr:r=k:=if_pos h
      rw[hr]
      interval_cases k
      · exact nz78
      · exact nz79
      exact nz8a
    · rw[show r=7 from if_neg h]
      exact nz8b
 refine⟨restrict (stop u r) (table u r v),?_,?_⟩
 · intro x he
   have hru:stop u r≤ stop u k:=by unfold stop;dsimp[r];split<;>omega
   exact if_neg (not_le.mpr (hru.trans_lt he))
 intro x hx hk
 have hy:u≤wt x+r:=by dsimp[r];split<;>omega
 have h₀:=List.all_eq_true.mp hh v (in_list (by omega))
 simp only[if_pos hv] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx hy),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def pos(x:Shape):Tri:=(x 1,x 2,x 3)
theorem pos_ord(x:Shape):wt (pos x)= ord x:=(ord_eq x).symm
theorem pos_degree(x:Shape):x.degree=x 0+size (pos x):=by
 rw[deg_eq];unfold pos size;dsimp;omega
def cell(a b c d:ℕ):Shape:=
 Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c+Finsupp.single 3 d
@[simp] theorem pos_cell (a b c d:ℕ):pos (cell a b c d)=(b,c,d):=by
 simp[cell,pos,Finsupp.single_apply]
@[simp] theorem degree_cell (a b c d:ℕ):(cell a b c d).degree=a+b+c+d:=by
 simp[deg_eq,cell,Finsupp.single_apply]
theorem cell_eq(x:Shape):cell (x 0) (x 1) (x 2) (x 3)=x:=by
 ext i
 fin_cases i<;>simp[cell,Finsupp.single_apply]
theorem cell_monomial(a b c d:ℕ)(P:Polynomial k):
  monomial (cell a b c d) P=cc P*xx 0^a*xx 1^b*xx 2^c*xx 3^d:=by
 simp only[cell,monomial_add_single]
 rw[←zero_add (Finsupp.single (0:Coord) a),monomial_add_single]
 rfl
def probe(t:ℕ)(f:Tri→ℤ):Form k →ₗ[Polynomial k] Polynomial k:=
 ∑x∈entries t (3*t) t,
  (if x.degree=t then (f (pos x):Polynomial k) else 0)•lcoeff (Polynomial k) x
theorem probe_apply(t:ℕ)(f:Tri→ℤ)(G:Form k):
  probe t f G= ∑x∈entries t (3*t) t,
   (if x.degree=t then (f (pos x):Polynomial k) else 0)*G.coeff x:=by
 simp only[probe,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
 rfl
theorem probe_monomial(t:ℕ)(f:Tri→ℤ)(x:Shape)(P:Polynomial k):
  probe t f (monomial x P)=(if x.degree=t then (f (pos x):Polynomial k) else 0)*P:=by
 rw[probe_apply]
 simp only[coeff_monomial,mul_ite,mul_zero,Finset.sum_ite_eq]
 split
 · rfl
 next h=>
  have hx:x.degree≠t:=by
   intro hx
   apply h
   apply entry.mpr
   rw[ord_eq,deg_eq] at *
   omega
  rw[if_neg hx,zero_mul]
theorem probe_bound{w:ℕ}{f:Tri→ℤ}(hf:∀v,w<wt v→f v=0)
  (h:lineX α^(m+u)∣dilation α 1 G)(hq:t+w+j≤ m+u):
  localX α^j∣probe t f G:=by
 rw[probe_apply]
 apply Finset.dvd_sum
 intro x hx
 split
 next ht=>
  by_cases hw:w<ord x
  · rw[hf (pos x) ((pos_ord x).symm ▸ hw),Int.cast_zero,zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (scaled_coeff h x)) _
 rw[zero_mul]
 exact dvd_zero _
theorem shift_pow(v:Form k)(a:Polynomial k)(n:ℕ):
  (v+cc a)^n =
   ∑r∈range (n+1),cc (a^(n-r)*n.choose r)*v^r:=by
 rw[add_pow]
 apply Finset.sum_congr rfl
 intro r _
 rw[map_mul,map_natCast,map_pow]
 ring
theorem step_pow(v w:Form k)(n:ℕ):
  (v-w)^n= ∑r∈range (n+1),cc (signBin n r:Polynomial k)*v^(n-r)*w^r:=by
 rw[sub_eq_add_neg,add_comm,add_pow]
 apply Finset.sum_congr rfl
 intro r _
 simp only[signBin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
  map_mul,map_pow,map_neg,map_one,map_natCast]
 rw[show -w=(-1:Form k)*w by ring,mul_pow]
 ring
def scalar(x:Tri):Polynomial k:=(-2)^x.2.1*6^x.2.2
theorem delta_pos(β:k)(x:Shape)(P:Polynomial k):
  delta β (monomial x P) =
   cc (P*scalar (pos x))*(xx 0+cc (Polynomial.C β))^(x 0) *
    (xx 0-xx 1)^(x 1)*(xx 1-xx 2)^(x 2)*(xx 2-xx 3)^(x 3):=by
 have he:=cell_monomial (x 0) (x 1) (x 2) (x 3) P
 rw[cell_eq] at he
 rw[he]
 simp only[delta,map_mul,map_pow,aeval_X,algHom_C,algebraMap_eq]
 simp[scalar,pos,mul_pow]
 rw[show xx 2-xx 1=(-(1:Form k))*(xx 1-xx 2) by ring,mul_pow]
 ring
end Aster71.Contact.Harvest
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem take_step(f:Tri→ℤ)(t a b c h:ℕ)(P:Polynomial k):
  probe t f (cc P*xx 0^h*(xx 0-xx 1)^a*(xx 1-xx 2)^b*(xx 2-xx 3)^c) =
   (if h+(a+b+c)=t then P else 0)*(moment (a,b,c) f:Polynomial k):=by
 simp only[moment,Int.cast_sum,Finset.mul_sum]
 rw[step_pow,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,map_sum]
 refine Finset.sum_congr rfl fun i hi=> ?_
 rw[step_pow,Finset.mul_sum,Finset.sum_mul,map_sum]
 refine Finset.sum_congr rfl fun j hj=> ?_
 rw[step_pow,Finset.mul_sum,map_sum]
 refine Finset.sum_congr rfl fun r hr=> ?_
 rw[mem_range] at hi hj hr
 have he:cc P*xx 0^h*(cc (signBin a i)*xx 0^(a-i)*xx 1^i) *
   (cc (signBin b j)*xx 1^(b-j)*xx 2^j) *
   (cc (signBin c r)*xx 2^(c-r)*xx 3^r) =
   monomial (cell (h+(a-i)) (i+(b-j)) (j+(c-r)) r)
    (P*(signBin a i*signBin b j*signBin c r:ℤ)):=by
  rw[cell_monomial]
  simp only[pow_add,Int.cast_mul,map_mul]
  ring
 rw[he,probe_monomial,degree_cell,pos_cell]
 rw[show h+(a-i)+(i+(b-j))+(j+(c-r))+r=h+(a+b+c) by omega]
 simp only[expo,Int.cast_mul]
 split<;>ring
def shiftAmount(β:k)(t:ℕ)(x:Shape):Polynomial k:=
 ∑h∈range (x 0+1),if h+size (pos x)=t then
  (Polynomial.C β)^(x 0-h)*(x 0).choose h else 0
theorem shiftAmount_eq(β:k)(x:Shape)(j:ℕ)(P:Polynomial k):
  P*shiftAmount β (size (pos x)+j) x =
   (Polynomial.taylor (Polynomial.C β) (Polynomial.monomial (x 0) P)).coeff j:=by
 rw[shiftAmount,Polynomial.taylor_monomial,Polynomial.coeff_C_mul,
  Polynomial.coeff_X_add_C_pow]
 simp_rw [show ∀h,(h+size (pos x)=size (pos x)+j)↔j=h by intro h;omega]
 rw[Finset.sum_ite_eq]
 split
 · rfl
 next hn=>
  rw[mem_range] at hn
  rw[Nat.choose_eq_zero_of_lt (by omega:x 0<j),Nat.cast_zero,mul_zero,mul_zero,mul_zero]
theorem probe_delta(f:Tri→ℤ)(β:k)(t:ℕ)(x:Shape)(P:Polynomial k):
  probe t f (delta β (monomial x P)) =
   P*shiftAmount β t x*scalar (pos x)*(moment (pos x) f:Polynomial k):=by
 rw[delta_pos,shift_pow,shiftAmount]
 simp only[Finset.sum_mul,Finset.mul_sum,map_sum]
 refine Finset.sum_congr rfl fun h _=> ?_
 rw[←mul_assoc,←map_mul,take_step]
 simp only[size,pos]
 split<;>ring
end Aster71.Contact.Harvest
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
theorem cleared{a:ℕ}(hg:G∈box k a u u)(he:dilation α 0 G=lineX α^u*H)
  (x:Shape)(hx:wt (pos x)≤u):
  G.coeff x=localX α^(u-wt (pos x))*H.coeff x:=by
 have hy:=congrArg (fun P:Form k=>P.coeff x) he
 rw[dilation_coeff,zero_mul,add_zero,lineX,←map_pow,MvPolynomial.coeff_C_mul] at hy
 apply mul_left_cancel₀ (pow_ne_zero (ord x) (show localX α≠0 from Polynomial.X_sub_C_ne_zero α))
 rw[←mul_assoc,←pow_add,←pos_ord x,Nat.add_sub_of_le hx]
 rwa[pos_ord]
@[simp] theorem head_pos (ν:Shape) (r:ℕ):pos (ν+Finsupp.single 0 r)=pos ν:=by
 simp[pos,Finsupp.single_apply]
theorem split_head(ν x:Shape)(hν:ν 0=0)(hx:pos x=pos ν):
  x=ν+Finsupp.single 0 (x 0):=by
 simp only[pos,Prod.mk.injEq] at hx
 ext i
 fin_cases i<;>simp[hν,hx.1,hx.2.1,hx.2.2,Finsupp.single_apply]
theorem gather(hν:ν 0=0){h:Poly}
  (he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r)):
  h=∑x∈G.support,if pos x=pos ν then Polynomial.monomial (x 0) (G.coeff x) else 0:=by
 apply Polynomial.ext;intro r
 rw[he,Polynomial.finsetSum_coeff]
 rw[Finset.sum_eq_single (ν+Finsupp.single 0 r)]
 · rw[if_pos (head_pos ..),Polynomial.coeff_monomial]
   simp[hν]
 · intro x hx hnx
   split
   next he=>
    rw[Polynomial.coeff_monomial]
    have hr:x 0≠r:=fun hr=>hnx ((split_head ν x hν he).trans (by rw[hr]))
    simp[hr,Ne.symm hr,Finsupp.single_apply]
   exact Polynomial.coeff_zero _
 · intro hx
   simp[MvPolynomial.notMem_support_iff.mp hx]
theorem taylor_sum(hν:ν 0=0){h:Poly}
  (he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))(β:k)(j:ℕ):
  (Polynomial.taylor (Polynomial.C β) h).coeff j =
   ∑x∈G.support,if pos x=pos ν then
    G.coeff x*shiftAmount β (size (pos ν)+j) x else 0:=by
 rw[gather hν he,map_sum,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro x _
 split
 next hx=>rw[←hx,shiftAmount_eq]
 rw[map_zero,Polynomial.coeff_zero]
theorem scalar_unit[CharP k 2130706433](v:Tri):IsUnit (scalar (k:=k) v):=by
 obtain⟨s⟩:=scales_exist k
 have h2:IsUnit (2:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.A,s.left⟩
 have h6:IsUnit (6:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.B,s.right⟩
 exact(h2.neg.pow _).mul (h6.pow _)
theorem probe_diff(hν:ν 0=0)(hw:wt (pos ν)=u)
  {h:Poly}(he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))
  {a:ℕ}(hg:G∈box k a u u)(hG:dilation α 0 G=lineX α^u*H)
  {f:Tri→ℤ}
  (hf:∀x,wt x≤u→u≤wt x+b→moment x f=if x=pos ν then 1 else 0)
  (β:k)(j:ℕ):
  localX α^(b+1)∣probe (size (pos ν)+j) f (delta β G) -
   (Polynomial.taylor (Polynomial.C β) h).coeff j*scalar (pos ν):=by
 rw[taylor_sum hν he]
 rw[show delta β G= ∑x∈G.support,delta β (monomial x (G.coeff x)) from
   by rw[←map_sum,←MvPolynomial.as_sum],map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro x hx
 have ho:wt (pos x)≤u:=(pos_ord x).le.trans (entry.mp (mem_box.mp hg x hx)).2.1
 rw[probe_delta]
 by_cases hk:u≤wt (pos x)+b
 · rw[hf _ ho hk]
   split
   next hv=>rw[hv,Int.cast_one,mul_one,sub_self];exact dvd_zero _
   rw[Int.cast_zero,mul_zero,zero_mul,sub_self]
   exact dvd_zero _
 have hn:pos x≠pos ν:=fun h₀=>hk (by rw[h₀,hw];omega)
 rw[if_neg hn,zero_mul,sub_zero]
 have hd:localX α^(b+1)∣G.coeff x:=by
  rw[cleared hg hG x ho]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
theorem ncZ4[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+(u+2)/3≤ν.degree+2*z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 obtain⟨f,hf,hf'⟩:=recoverable (k:=z) hu h₀
 have h₁:=probe_diff hν h₀ he' hg hG hf' β j
 have h₂:m+u<(size (pos ν)+j)+stop u z+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 dsimp only[stop] at h₂
 change m≤ν.degree+z+j∧m+(u+2)/3≤ν.degree+2*z+j
 omega
open Scalar7109.Discs in
theorem no2x[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m):
  m≤ν.degree+level α β 1 h∧m+(u+2)/3≤ν.degree+level α β 2 h:=by
 constructor
 · obtain⟨j,hj,h⟩:=attained hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(ncZ4 hu hν hw hH he hm hj).1
 obtain⟨j,hj,h⟩:=attained hne α β 2
 rw[h,←add_assoc ν.degree]
 exact(ncZ4 hu hν hw hH he hm hj).2
end Aster71.Contact.Harvest
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19
open Finset Polynomial
open scoped Classical
abbrev R:=Polynomial (Polynomial ℤ)
abbrev S:=Polynomial R
abbrev Func:=S →+ ℤ
def B:R:=Polynomial.C Polynomial.X
def V:R:=2*B-1-Polynomial.X
def Y₁:S:=1-Polynomial.X
def Y₂:S:=Polynomial.X-Polynomial.X^2*Polynomial.C B
def Y₃:S:=Polynomial.X^2*Polynomial.C B-Polynomial.X^3*Polynomial.C V
def D₁:S:= -Polynomial.X
def D₂:S:=Polynomial.X^2*Polynomial.C (1-B)
def D₃:S:=Polynomial.X^3*Polynomial.C Polynomial.X
def raw(x:Tri):S:=Y₁^x.1*Y₂^x.2.1*Y₃^x.2.2
def sample(x:Tri):S:=Polynomial.C (B^x.2.1*V^x.2.2)*Polynomial.X^wt x
def band(w:ℕ)(F:Func):Prop:= ∀y,w<wt y→F (sample y)=0
theorem sub_pow_aux{A:Type} [CommRing A](P Q:A)(n:ℕ):
  (P-Q)^n= ∑i∈range (n+1),(signBin n i:A)*P^(n-i)*Q^i:=by
 rw[show P-Q= -Q+P by ring,_root_.add_pow]
 refine sum_congr rfl fun i _=> ?_
 simp only[signBin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
  Int.cast_natCast,neg_eq_neg_one_mul Q,mul_pow]
 ring
theorem sub_pow(P Q:S)(n:ℕ):
  (P-Q)^n= ∑i∈range (n+1),(signBin n i:S)*P^(n-i)*Q^i:=
 sub_pow_aux P Q n
theorem raw_moment(F:Func)(x:Tri):
  F (raw x)=moment x (fun y=>F (sample y)):=by
 rcases x with ⟨a,b,c⟩
 unfold raw Y₁ Y₂ Y₃ moment
 rw[sub_pow,Finset.sum_mul,Finset.sum_mul,map_sum]
 simp_rw [sub_pow (Polynomial.X:S),Finset.mul_sum,Finset.sum_mul,map_sum]
 simp_rw [sub_pow,Finset.mul_sum,map_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun l _=> ?_
 rw[←show ∀(n:ℤ) (P:S),F (n•P)=n*F P by
  intro n P;rw[map_zsmul,zsmul_eq_mul,Int.cast_id]]
 congr 1
 simp only[sample,expo,wt,zsmul_eq_mul,Int.cast_mul,map_mul,map_pow,pow_add,pow_mul,
  mul_pow,one_pow]
 ring
structure Tag where
 a:ℕ
 b:ℕ
 c:ℕ
 i:ℕ
 j:ℕ
 l:ℕ
 deriving DecidableEq
def Tag.w(z:Tag):=z.a+2*z.b+3*z.c+z.i+2*z.j+3*z.l
def Tag.n(z:Tag):=z.a+z.b+z.c
def Tag.r(z:Tag):=z.i+z.j+z.l
def Tag.p(z:Tag):=z.b+2*z.c+z.i+2*z.j+3*z.l
def Tag.val(z:Tag):S:=Y₁^z.a*Y₂^z.b*Y₃^z.c*D₁^z.i*D₂^z.j*D₃^z.l
def Tag.normal(z:Tag):Prop:=(0<z.a→z.i=0∧z.j=0)∧(0<z.b→z.i≤1)
def Tag.good(z:Tag)(u k:ℕ):Prop:=z.w=u∧z.r≤k∧z.normal
theorem reduce₁:Y₁*D₁=D₂-Y₂:=by
 unfold Y₁ Y₂ D₁ D₂
 rw[map_sub,map_one]
 ring
theorem reduce₂:Y₁*D₂=D₃-Y₂*D₁-Y₃:=by
 unfold Y₁ Y₂ Y₃ D₁ D₂ D₃ V
 simp only[map_sub,map_one,map_mul,map_ofNat]
 ring
theorem reduce₃:Y₂*D₁^2=D₁*D₃-Y₃*D₁-D₂^2+Y₂*D₂:=by
 unfold Y₂ Y₃ D₁ D₂ D₃ V
 simp only[map_sub,map_one,map_mul,map_ofNat]
 ring
theorem reduce₀:Y₁-D₁=1:=by
 unfold Y₁ D₁
 ring
theorem neginv(n:ℕ):(-1:ℤ)^n*(-1)^n=1:=by
 rw[←mul_pow];simp
def takeCoeff{A:Type} [Semiring A](n:ℕ):Polynomial A →+ A:=
 (lcoeff A n).toAddMonoidHom
end Aster71.Contact.Harvest.CrossJet19
end
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tablePlus:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 6,0,3,(0,3,0),t=>if t=0 then 8 else if t=1 then 8 else if t=2 then 8 else if t=3 then 4 else 0
 | 6,0,3,(1,1,1),t=>if t=0 then 48 else if t=1 then 28 else if t=8 then 12 else if t=2 then 8 else if t=9 then 4 else 0
 | 6,0,3,(2,2,0),t=>if t=0 then 36 else if t=1 then 16 else if t=2 then 4 else 0
 | 6,0,3,(3,0,1),t=>if t=0 then 24 else if t=1 then 4 else if t=8 then 4 else 0
 | 6,0,3,(4,1,0),t=>if t=0 then 24 else if t=1 then 4 else 0
 | 6,0,3,(6,0,0),t=>if t=0 then 4 else 0
 | 6,1,3,(0,3,0),t=>if t=0 then -40 else if t=1 then -20 else if t=8 then -12 else if t=2 then -4 else if t=32 then -12 else if t=9 then -4 else if t=3 then 4 else if t=33 then -4 else if t=4 then 4 else 0
 | 6,1,3,(1,1,1),t=>if t=0 then -120 else if t=1 then -60 else if t=8 then -44 else if t=2 then -28 else if t=32 then -32 else if t=9 then -16 else if t=3 then -12 else if t=16 then -8 else if t=33 then -8 else if t=10 then -4 else if t=4 then -4 else 0
 | 6,1,3,(2,2,0),t=>if t=0 then -180 else if t=1 then -80 else if t=8 then -48 else if t=2 then -24 else if t=32 then -48 else if t=9 then -12 else if t=33 then -12 else if t=4 then 4 else 0
 | 6,1,3,(3,0,1),t=>if t=0 then -60 else if t=1 then -20 else if t=8 then -20 else if t=2 then -4 else if t=32 then -12 else if t=9 then -4 else if t=16 then -4 else 0
 | 6,1,3,(4,1,0),t=>if t=0 then -120 else if t=1 then -40 else if t=8 then -28 else if t=2 then -8 else if t=32 then -28 else if t=9 then -4 else if t=33 then -4 else 0
 | 6,1,3,(6,0,0),t=>if t=0 then -20 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 6,2,3,(0,3,0),t=>if t=0 then -40 else if t=1 then -40 else if t=8 then -24 else if t=2 then -32 else if t=32 then -20 else if t=9 then -20 else if t=3 then -20 else if t=16 then -8 else if t=33 then -16 else if t=10 then -12 else if t=4 then -8 else if t=40 then -4 else if t=17 then -4 else if t=34 then -8 else if t=11 then -4 else 0
 | 6,2,3,(1,1,1),t=>if t=0 then 120 else if t=1 then 80 else if t=8 then 64 else if t=2 then 48 else if t=32 then 60 else if t=9 then 36 else if t=3 then 24 else if t=16 then 24 else if t=33 then 32 else if t=10 then 16 else if t=4 then 8 else if t=40 then 20 else if t=17 then 8 else if t=34 then 12 else if t=11 then 4 else 0
 | 6,2,3,(2,2,0),t=>if t=0 then 60 else if t=8 then 16 else if t=2 then -24 else if t=32 then 24 else if t=9 then -12 else if t=3 then -24 else if t=33 then -4 else if t=10 then -16 else if t=4 then -12 else if t=40 then 8 else if t=17 then -8 else if t=34 then -8 else if t=11 then -8 else 0
 | 6,2,3,(3,0,1),t=>if t=0 then 120 else if t=1 then 80 else if t=8 then 64 else if t=2 then 48 else if t=32 then 56 else if t=9 then 36 else if t=3 then 24 else if t=16 then 24 else if t=33 then 28 else if t=10 then 16 else if t=4 then 8 else if t=40 then 16 else if t=17 then 8 else if t=34 then 8 else if t=11 then 4 else 0
 | 6,2,3,(4,1,0),t=>if t=0 then 120 else if t=1 then 40 else if t=8 then 44 else if t=32 then 48 else if t=9 then 4 else if t=3 then -12 else if t=16 then 8 else if t=33 then 8 else if t=10 then -8 else if t=4 then -8 else if t=40 then 12 else if t=17 then -4 else if t=34 then -4 else if t=11 then -4 else 0
 | 6,2,3,(6,0,0),t=>if t=0 then 40 else if t=1 then 16 else if t=8 then 16 else if t=2 then 4 else if t=32 then 16 else if t=9 then 4 else if t=16 then 4 else if t=33 then 4 else if t=40 then 4 else 0
 | 6,3,4,(2,2,0),t=>if t=0 then -36 else if t=1 then -20 else if t=8 then -24 else if t=2 then -8 else if t=32 then -24 else if t=9 then -12 else if t=16 then -16 else if t=33 then -12 else if t=10 then -4 else if t=4 then 4 else if t=40 then -16 else if t=17 then -8 else if t=34 then -4 else if t=5 then 4 else 0
 | 6,3,4,(3,0,1),t=>if t=0 then -24 else if t=1 then -20 else if t=8 then -16 else if t=2 then -16 else if t=32 then -16 else if t=9 then -12 else if t=3 then -12 else if t=16 then -8 else if t=33 then -12 else if t=10 then -8 else if t=4 then -8 else if t=40 then -8 else if t=17 then -4 else if t=34 then -8 else if t=11 then -4 else if t=5 then -4 else 0
 | 6,3,4,(4,1,0),t=>if t=0 then -96 else if t=1 then -60 else if t=8 then -60 else if t=2 then -32 else if t=32 then -60 else if t=9 then -32 else if t=3 then -12 else if t=16 then -32 else if t=33 then -32 else if t=10 then -12 else if t=40 then -32 else if t=17 then -12 else if t=34 then -12 else if t=5 then 4 else 0
 | 6,3,4,(6,0,0),t=>if t=0 then -40 else if t=1 then -24 else if t=8 then -24 else if t=2 then -12 else if t=32 then -24 else if t=9 then -12 else if t=3 then -4 else if t=16 then -12 else if t=33 then -12 else if t=10 then -4 else if t=40 then -12 else if t=17 then -4 else if t=34 then -4 else 0
 | 6,2,5,(4,1,0),t=>if t=0 then -50 else if t=1 then -40 else if t=8 then -28 else if t=2 then -28 else if t=32 then -20 else if t=9 then -18 else if t=3 then -16 else if t=16 then -8 else if t=33 then -10 else if t=10 then -8 else if t=4 then -6 else 0
 | 6,2,5,(6,0,0),t=>if t=0 then -30 else if t=1 then -24 else if t=8 then -16 else if t=2 then -16 else if t=32 then -12 else if t=9 then -10 else if t=3 then -8 else if t=16 then -4 else if t=33 then -6 else if t=10 then -4 else if t=4 then -2 else 0
 | 6,4,5,(4,1,0),t=>if t=0 then 24 else if t=1 then 20 else if t=8 then 20 else if t=2 then 16 else if t=32 then 20 else if t=9 then 16 else if t=3 then 12 else if t=16 then 16 else if t=33 then 16 else if t=10 then 12 else if t=4 then 8 else if t=40 then 16 else if t=17 then 12 else if t=34 then 12 else if t=11 then 8 else if t=5 then 4 else 0
 | 6,4,5,(6,0,0),t=>if t=0 then 20 else if t=1 then 16 else if t=8 then 16 else if t=2 then 12 else if t=32 then 16 else if t=9 then 12 else if t=3 then 8 else if t=16 then 12 else if t=33 then 12 else if t=10 then 8 else if t=4 then 4 else if t=40 then 12 else if t=17 then 8 else if t=34 then 8 else if t=11 then 4 else 0
 | 7,0,3,(0,2,1),t=>if t=0 then 28 else if t=1 then 28 else if t=8 then 8 else if t=2 then 28 else if t=9 then 8 else if t=3 then 12 else if t=10 then 4 else 0
 | 7,0,3,(1,0,2),t=>if t=0 then 28 else if t=1 then 16 else if t=8 then 16 else if t=2 then 4 else if t=9 then 4 else if t=16 then 4 else 0
 | 7,0,3,(1,3,0),t=>if t=0 then 28 else if t=1 then 20 else if t=2 then 12 else if t=3 then 4 else 0
 | 7,0,3,(2,1,1),t=>if t=0 then 84 else if t=1 then 36 else if t=8 then 16 else if t=2 then 8 else if t=9 then 4 else 0
 | 7,0,3,(3,2,0),t=>if t=0 then 56 else if t=1 then 20 else if t=2 then 4 else 0
 | 7,0,3,(4,0,1),t=>if t=0 then 28 else if t=1 then 4 else if t=8 then 4 else 0
 | 7,0,3,(5,1,0),t=>if t=0 then 28 else if t=1 then 4 else 0
 | 7,0,3,(7,0,0),t=>if t=0 then 4 else 0
 | 7,1,3,(0,2,1),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -48 else if t=2 then 12 else if t=32 then -40 else if t=9 then -4 else if t=3 then 24 else if t=16 then -8 else if t=33 then -4 else if t=10 then 8 else if t=4 then 12 else if t=40 then -4 else if t=34 then 4 else if t=11 then 4 else 0
 | 7,1,3,(1,0,2),t=>if t=0 then -168 else if t=1 then -108 else if t=8 then -68 else if t=2 then -68 else if t=32 then -52 else if t=9 then -36 else if t=3 then -36 else if t=16 then -16 else if t=33 then -24 else if t=10 then -16 else if t=4 then -12 else if t=40 then -8 else if t=17 then -4 else if t=34 then -8 else if t=11 then -4 else 0
 | 7,1,3,(1,3,0),t=>if t=0 then -168 else if t=1 then -128 else if t=8 then -48 else if t=2 then -68 else if t=32 then -48 else if t=9 then -28 else if t=3 then -24 else if t=33 then -28 else if t=10 then -8 else if t=4 then -4 else if t=34 then -8 else 0
 | 7,1,3,(2,1,1),t=>if t=0 then -504 else if t=1 then -144 else if t=8 then -144 else if t=2 then -4 else if t=32 then -112 else if t=9 then -20 else if t=3 then 24 else if t=16 then -24 else if t=33 then -8 else if t=10 then 8 else if t=4 then 12 else if t=40 then -12 else if t=34 then 8 else if t=11 then 4 else 0
 | 7,1,3,(3,2,0),t=>if t=0 then -336 else if t=1 then -156 else if t=8 then -76 else if t=2 then -56 else if t=32 then -76 else if t=9 then -24 else if t=3 then -12 else if t=33 then -24 else if t=10 then -4 else if t=34 then -4 else 0
 | 7,1,3,(4,0,1),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -48 else if t=2 then -8 else if t=32 then -36 else if t=9 then -8 else if t=16 then -8 else if t=33 then -4 else if t=40 then -4 else 0
 | 7,1,3,(5,1,0),t=>if t=0 then -168 else if t=1 then -48 else if t=8 then -32 else if t=2 then -8 else if t=32 then -32 else if t=9 then -4 else if t=33 then -4 else 0
 | 7,1,3,(7,0,0),t=>if t=0 then -24 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 7,2,3,(0,2,1),t=>if t=0 then 56 else if t=8 then 20 else if t=2 then -20 else if t=32 then 20 else if t=9 then -4 else if t=3 then -20 else if t=16 then 8 else if t=33 then -4 else if t=10 then -8 else if t=4 then -12 else if t=40 then 8 else if t=34 then -8 else if t=11 then -4 else if t=5 then -4 else if t=64 then 8 else if t=24 then 4 else if t=35 then -4 else 0
 | 7,2,3,(1,0,2),t=>if t=0 then 84 else if t=1 then 60 else if t=8 then 40 else if t=2 then 40 else if t=32 then 40 else if t=9 then 24 else if t=3 then 24 else if t=16 then 12 else if t=33 then 24 else if t=10 then 12 else if t=4 then 12 else if t=40 then 12 else if t=17 then 4 else if t=34 then 12 else if t=11 then 4 else if t=5 then 4 else if t=64 then 12 else if t=41 then 4 else if t=35 then 4 else 0
 | 7,2,3,(1,3,0),t=>if t=0 then 168 else if t=1 then 40 else if t=8 then 60 else if t=2 then -20 else if t=32 then 60 else if t=9 then 4 else if t=3 then -36 else if t=16 then 16 else if t=33 then 4 else if t=10 then -12 else if t=4 then -28 else if t=40 then 16 else if t=34 then -12 else if t=11 then -8 else if t=5 then -12 else if t=64 then 16 else if t=35 then -8 else 0
 | 7,2,3,(2,1,1),t=>if t=0 then 448 else if t=1 then 240 else if t=8 then 200 else if t=2 then 120 else if t=32 then 184 else if t=9 then 88 else if t=3 then 56 else if t=16 then 64 else if t=33 then 76 else if t=10 then 32 else if t=4 then 24 else if t=40 then 52 else if t=17 then 16 else if t=34 then 24 else if t=11 then 8 else if t=5 then 8 else if t=64 then 40 else if t=24 then 8 else if t=41 then 8 else if t=35 then 4 else 0
 | 7,2,3,(3,2,0),t=>if t=0 then 504 else if t=1 then 180 else if t=8 then 180 else if t=2 then 20 else if t=32 then 180 else if t=9 then 36 else if t=3 then -36 else if t=16 then 40 else if t=33 then 36 else if t=10 then -12 else if t=4 then -36 else if t=40 then 40 else if t=34 then -12 else if t=11 then -12 else if t=5 then -16 else if t=64 then 40 else if t=35 then -12 else 0
 | 7,2,3,(4,0,1),t=>if t=0 then 224 else if t=1 then 120 else if t=8 then 100 else if t=2 then 60 else if t=32 then 88 else if t=9 then 44 else if t=3 then 28 else if t=16 then 32 else if t=33 then 36 else if t=10 then 16 else if t=4 then 12 else if t=40 then 24 else if t=17 then 8 else if t=34 then 12 else if t=11 then 4 else if t=5 then 4 else if t=64 then 16 else if t=24 then 4 else if t=41 then 4 else if t=35 then 4 else 0
 | 7,2,3,(5,1,0),t=>if t=0 then 336 else if t=1 then 120 else if t=8 then 116 else if t=2 then 20 else if t=32 then 116 else if t=9 then 24 else if t=3 then -12 else if t=16 then 24 else if t=33 then 24 else if t=10 then -4 else if t=4 then -12 else if t=40 then 24 else if t=34 then -4 else if t=11 then -4 else if t=5 then -4 else if t=64 then 24 else if t=35 then -4 else 0
 | 7,2,3,(7,0,0),t=>if t=0 then 60 else if t=1 then 20 else if t=8 then 20 else if t=2 then 4 else if t=32 then 20 else if t=9 then 4 else if t=16 then 4 else if t=33 then 4 else if t=40 then 4 else if t=64 then 4 else 0
 | 7,3,4,(1,3,0),t=>if t=0 then 28 else if t=1 then 40 else if t=8 then 20 else if t=2 then 40 else if t=32 then 16 else if t=9 then 24 else if t=3 then 32 else if t=16 then 8 else if t=33 then 20 else if t=10 then 20 else if t=4 then 20 else if t=40 then 4 else if t=17 then 8 else if t=34 then 16 else if t=11 then 12 else if t=5 then 8 else if t=24 then -4 else if t=41 then 4 else if t=18 then 4 else if t=35 then 8 else if t=12 then 4 else 0
 | 7,3,4,(2,1,1),t=>if t=0 then -168 else if t=1 then -120 else if t=8 then -100 else if t=2 then -80 else if t=32 then -96 else if t=9 then -64 else if t=3 then -48 else if t=16 then -48 else if t=33 then -60 else if t=10 then -36 else if t=4 then -24 else if t=40 then -44 else if t=17 then -24 else if t=34 then -32 else if t=11 then -16 else if t=5 then -8 else if t=64 then -40 else if t=24 then -12 else if t=41 then -20 else if t=18 then -8 else if t=35 then -12 else if t=12 then -4 else 0
 | 7,3,4,(3,2,0),t=>if t=0 then -168 else if t=1 then -60 else if t=8 then -80 else if t=32 then -88 else if t=9 then -16 else if t=3 then 24 else if t=16 then -32 else if t=33 then -24 else if t=10 then 12 else if t=4 then 24 else if t=40 then -40 else if t=34 then 4 else if t=11 then 16 else if t=5 then 12 else if t=64 then -48 else if t=24 then -12 else if t=41 then -8 else if t=18 then 8 else if t=35 then 8 else if t=12 then 8 else 0
 | 7,3,4,(4,0,1),t=>if t=0 then -168 else if t=1 then -120 else if t=8 then -100 else if t=2 then -80 else if t=32 then -92 else if t=9 then -64 else if t=3 then -48 else if t=16 then -48 else if t=33 then -56 else if t=10 then -36 else if t=4 then -24 else if t=40 then -40 else if t=17 then -24 else if t=34 then -28 else if t=11 then -16 else if t=5 then -8 else if t=64 then -32 else if t=24 then -12 else if t=41 then -16 else if t=18 then -8 else if t=35 then -8 else if t=12 then -4 else 0
 | 7,3,4,(5,1,0),t=>if t=0 then -252 else if t=1 then -120 else if t=8 then -124 else if t=2 then -40 else if t=32 then -128 else if t=9 then -44 else if t=16 then -48 else if t=33 then -48 else if t=10 then -4 else if t=4 then 12 else if t=40 then -52 else if t=17 then -8 else if t=34 then -8 else if t=11 then 8 else if t=5 then 8 else if t=64 then -56 else if t=24 then -12 else if t=41 then -12 else if t=18 then 4 else if t=35 then 4 else if t=12 then 4 else 0
 | 7,3,4,(7,0,0),t=>if t=0 then -80 else if t=1 then -40 else if t=8 then -40 else if t=2 then -16 else if t=32 then -40 else if t=9 then -16 else if t=3 then -4 else if t=16 then -16 else if t=33 then -16 else if t=10 then -4 else if t=40 then -16 else if t=17 then -4 else if t=34 then -4 else if t=64 then -16 else if t=24 then -4 else if t=41 then -4 else 0
 | 7,2,5,(3,2,0),t=>if t=0 then -252 else if t=1 then -160 else if t=8 then -130 else if t=2 then -90 else if t=32 then -98 else if t=9 then -70 else if t=3 then -42 else if t=16 then -48 else if t=33 then -46 else if t=10 then -30 else if t=4 then -14 else if t=40 then -24 else if t=17 then -16 else if t=34 then -14 else if t=11 then -8 else if t=5 then -2 else 0
 | 7,2,5,(4,0,1),t=>if t=0 then 42 else if t=1 then 10 else if t=8 then 15 else if t=2 then -5 else if t=32 then 11 else if t=9 then 1 else if t=3 then -9 else if t=16 then 4 else if t=33 then -1 else if t=10 then -3 else if t=4 then -7 else if t=40 then 2 else if t=34 then -3 else if t=11 then -2 else if t=5 then -3 else 0
 | 7,2,5,(5,1,0),t=>if t=0 then -252 else if t=1 then -180 else if t=8 then -134 else if t=2 then -110 else if t=32 then -102 else if t=9 then -78 else if t=3 then -54 else if t=16 then -48 else if t=33 then -54 else if t=10 then -34 else if t=4 then -18 else if t=40 then -24 else if t=17 then -16 else if t=34 then -18 else if t=11 then -8 else if t=5 then -2 else 0
 | 7,2,5,(7,0,0),t=>if t=0 then -66 else if t=1 then -50 else if t=8 then -35 else if t=2 then -31 else if t=32 then -27 else if t=9 then -21 else if t=3 then -15 else if t=16 then -12 else if t=33 then -15 else if t=10 then -9 else if t=4 then -5 else if t=40 then -6 else if t=17 then -4 else if t=34 then -5 else if t=11 then -2 else if t=5 then -1 else 0
 | 7,4,5,(3,2,0),t=>if t=0 then 56 else if t=1 then 36 else if t=8 then 40 else if t=2 then 20 else if t=32 then 40 else if t=9 then 24 else if t=3 then 8 else if t=16 then 28 else if t=33 then 24 else if t=10 then 12 else if t=40 then 28 else if t=17 then 16 else if t=34 then 12 else if t=11 then 4 else if t=5 then -4 else if t=64 then 28 else if t=24 then 20 else if t=41 then 16 else if t=18 then 8 else if t=35 then 4 else if t=6 then -4 else 0
 | 7,4,5,(4,0,1),t=>if t=0 then 28 else if t=1 then 24 else if t=8 then 20 else if t=2 then 20 else if t=32 then 20 else if t=9 then 16 else if t=3 then 16 else if t=16 then 12 else if t=33 then 16 else if t=10 then 12 else if t=4 then 12 else if t=40 then 12 else if t=17 then 8 else if t=34 then 12 else if t=11 then 8 else if t=5 then 8 else if t=64 then 12 else if t=24 then 4 else if t=41 then 8 else if t=18 then 4 else if t=35 then 8 else if t=12 then 4 else if t=6 then 4 else 0
 | 7,4,5,(5,1,0),t=>if t=0 then 140 else if t=1 then 96 else if t=8 then 96 else if t=2 then 60 else if t=32 then 96 else if t=9 then 60 else if t=3 then 32 else if t=16 then 60 else if t=33 then 60 else if t=10 then 32 else if t=4 then 12 else if t=40 then 60 else if t=17 then 32 else if t=34 then 32 else if t=11 then 12 else if t=64 then 60 else if t=24 then 32 else if t=41 then 32 else if t=18 then 12 else if t=35 then 12 else if t=6 then -4 else 0
 | 7,4,5,(7,0,0),t=>if t=0 then 60 else if t=1 then 40 else if t=8 then 40 else if t=2 then 24 else if t=32 then 40 else if t=9 then 24 else if t=3 then 12 else if t=16 then 24 else if t=33 then 24 else if t=10 then 12 else if t=4 then 4 else if t=40 then 24 else if t=17 then 12 else if t=34 then 12 else if t=11 then 4 else if t=64 then 24 else if t=24 then 12 else if t=41 then 12 else if t=18 then 4 else if t=35 then 4 else 0
 | _,_,_,_,_=>0
def plusRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tablePlus u k n v))=(if x=v then 4 else 0))
   else true
  else true
private theorem nu8a:plusRules 6 0 3 3=true :=Kq
private theorem nu8b:plusRules 6 1 3 2=true :=Kq
private theorem nu8c:plusRules 6 2 3 1=true :=Kq
private theorem nu8e:plusRules 6 3 4 1=true :=Kq
private theorem nu8d:plusRules 6 2 5 2=true :=Kq
private theorem nu8f:plusRules 6 4 5 1=true :=Kq
private theorem nu8p:plusRules 7 0 3 3=true :=Kq
private theorem nu8q:plusRules 7 1 3 2=true :=Kq
private theorem nu8r:plusRules 7 2 3 1=true :=Kq
private theorem nu8t:plusRules 7 3 4 1=true :=Kq
private theorem nu8s:plusRules 7 2 5 2=true :=Kq
private theorem nu8u:plusRules 7 4 5 1=true :=Kq
theorem plus_rules{u k n r:ℕ}(hu:u=6∨u=7)
  (hk:(n=3∧k<3∧r=3-k)∨(n=4∧k=3∧r=1) ∨
   n=5∧((k=2∧r=2)∨k=4∧r=1)):plusRules u k n r=true:=by
 rcases hu with rfl|rfl
 · rcases hk with ⟨rfl,hk,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
   · interval_cases k
     · exact nu8a
     · exact nu8b
     exact nu8c
   · exact nu8e
   · exact nu8d
   exact nu8f
 · rcases hk with ⟨rfl,hk,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
   · interval_cases k
     · exact nu8p
     · exact nu8q
     exact nu8r
   · exact nu8t
   · exact nu8s
   exact nu8u
theorem recover_plus{u k n r:ℕ}(hu:u=6∨u=7)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:plusRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tablePlus u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
end
section
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem scalar_unit4[CharP k 2130706433](v:Tri):
  IsUnit (scalar (k:=k) v*4):=by
 obtain⟨s⟩:=scales_exist k
 have h2:IsUnit (2:Polynomial k):=isUnit_iff_exists_inv.mpr ⟨s.A,s.left⟩
 rw[show(4:Polynomial k)=2*2 by norm_num]
 exact(scalar_unit _).mul (h2.mul h2)
theorem probe_plus_diff(hν:ν 0=0)(hw:wt (pos ν)=u)
  {h:Poly}(he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))
  {a:ℕ}(hg:G∈box k a u u)(hG:dilation α 0 G=lineX α^u*H)
  {f:Tri→ℤ}
  (hf:∀x,wt x≤u→u≤wt x+b→(wt x=u→n≤size x)→moment x f=if x=pos ν then 4 else 0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (β:k)(j:ℕ):
  localX α^(b+1)∣probe (size (pos ν)+j) f (delta β G) -
   (Polynomial.taylor (Polynomial.C β) h).coeff j*(scalar (pos ν)*4):=by
 rw[taylor_sum hν he]
 rw[show delta β G= ∑x∈G.support,delta β (monomial x (G.coeff x)) from
   by rw[←map_sum,←MvPolynomial.as_sum],map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro x hx
 have ho:wt (pos x)≤u:=(pos_ord x).le.trans (entry.mp (mem_box.mp hg x hx)).2.1
 rw[probe_delta]
 by_cases hk:u≤wt (pos x)+b
 · have he':wt (pos x)=u→n≤size (pos x):=by
    intro h₀
    apply hmin x _ ((pos_ord _).symm.trans h₀)
    have hx':=mem_support_iff.mp hx
    rw[cleared hg hG x ho,h₀,Nat.sub_self,pow_zero,one_mul] at hx'
    exact mem_support_iff.mpr hx'
   rw[hf _ ho hk he']
   split
   next hv=>rw[hv,Int.cast_ofNat,←mul_assoc,sub_self];exact dvd_zero _
   rw[Int.cast_zero,mul_zero,zero_mul,sub_self]
   exact dvd_zero _
 have hn:pos x≠pos ν:=fun h₀=>hk (by rw[h₀,hw];omega)
 rw[if_neg hn,zero_mul,sub_zero]
 have hd:localX α^(b+1)∣G.coeff x:=by
  rw[cleared hg hG x ho]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
theorem nB5r[CharP k 2130706433]{h:Poly}
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:plusRules u (Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)) n r=true)(hr':r≤u):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_plus hu h₀ hn hr
 have h₁:=probe_plus_diff hν h₀ he' hg hG hf' hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
end Aster71.Contact.Harvest
end
end
end
section
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable {k:Type} [Field k] {n d r s D z₀ e x y:ℕ}
 {P Q:Biv k} {α β:k}
def height (D:ℕ) (P:Biv k):ℕ:=
 P.support.sup fun i=>(P.coeff i).natDegree+D*i
theorem height_le:height D P≤z₀↔ ∀i,P.coeff i≠0→(P.coeff i).natDegree+D*i≤z₀:=by
 simp only[height,Finset.sup_le_iff,mem_support_iff]
theorem height_floor (h:P≠0) (D:ℕ):D*P.natDegree≤height D P:=by
 have h₁:P.coeff P.natDegree≠0:=by
  rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr h
 exact(Nat.le_add_left _ _).trans (height_le.mp le_rfl _ h₁)
theorem height_mul (hp:P≠0) (hq:Q≠0) (D:ℕ):
  height D P+height D Q≤height D (P*Q):=by
 have h:low (highGauge k) (-(D:ℤ)) (P*Q) (-(height D (P*Q):ℤ)):=by
  intro i hi
  have:=(height_le.mp le_rfl:∀i,(P*Q).coeff i≠0 →
   ((P*Q).coeff i).natDegree+D*i≤height D (P*Q)) i hi
  simp only[highGauge,neg_mul]
  push_cast at *
  omega
 obtain⟨i,hi,he⟩:=P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hp)
  (fun i=>(P.coeff i).natDegree+D*i)
 obtain⟨j,hj,hf⟩:=Q.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hq)
  (fun i=>(Q.coeff i).natDegree+D*i)
 have hs:=split_low _ _ h i j (mem_support_iff.mp hi) (mem_support_iff.mp hj)
 simp only[highGauge,neg_mul] at hs
 unfold height at hs ⊢
 rw[he,hf]
 omega
/-- The Sylvester determinant consumes d² shifts of height D. -/
theorem high (hp:P≠0) (hd:P.natDegree=d) (hd':0<d) (D:ℕ):
  (res P d).natDegree+D*(d*d)≤(d+(d-1))*height D P:=by
 let z₀:=height D P
 have hz:D*d≤z₀:=hd ▸ height_floor hp D
 have hZ:D≤z₀:=(Nat.le_mul_of_pos_right _ hd').trans hz
 have hle:=height_le.mp (show height D P≤z₀ from le_rfl)
 let r (i:Fin (d+(d-1))):=D*i.val
 let c (j:Fin (d+(d-1))):ℕ:=j.addCases
  (fun x:Fin d=>z₀-D+D*x.val) (fun x:Fin (d-1)=>z₀+D*x.val)
 have eq:(∑j,c j)+D*(d*d)=(d+(d-1))*z₀+∑i,r i:=by
  unfold c r
  rw[Fin.sum_univ_add,Fin.sum_univ_add]
  simp only[Fin.addCases_left,Fin.addCases_right,Fin.coe_castAdd,Fin.val_natAdd,
   Nat.mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  obtain⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd'.ne'
  obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le hZ
  rw[hq,Nat.add_sub_cancel_left,Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring
 have he:(res P d).natDegree≤(d+(d-1))*z₀-D*(d*d):=by
  apply det_high r c
  · intro i j
    unfold sylvester r c
    rw[Matrix.of_apply]
    induction j using Fin.addCases with
    | left j=>
     rw[Fin.addCases_left,Fin.addCases_left]
     split
     next hj=>
      rw[coeff_derivative]
      intro hn
      have he:=hle _ (left_ne_zero_of_mul hn)
      refine(Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
      rw[←Nat.cast_succ,natDegree_natCast,add_zero]
      rw[Nat.mul_succ,Nat.mul_sub] at he
      have:=Nat.mul_le_mul_left D hj.1
      omega
     exact fun hn=>(hn rfl).elim
    | right j=>
     rw[Fin.addCases_right,Fin.addCases_right]
     split
     next hj=>
      intro hn
      have he:=hle _ hn
      rw[Nat.mul_sub] at he
      have:=Nat.mul_le_mul_left D hj.1
      omega
     exact fun hn=>(hn rfl).elim
  omega
 have ht:D*(d*d)≤(d+(d-1))*z₀:=by
  rw[←Nat.mul_assoc,Nat.mul_comm (D*d)]
  exact Nat.mul_le_mul (by omega) hz
 exact(Nat.add_le_add_right he _).trans_eq (Nat.sub_add_cancel ht)
theorem taper {m:ℕ} (h:m≤n):
  2*(∑i:Fin n,(m-i.val))=m*(m+1):=by
 induction n generalizing m with
 | zero=>simp[show m=0 by omega]
 | succ n ih=>
  rcases m with _|m
  · simp
  rw[Fin.sum_univ_succ,Nat.mul_add]
  simp only[Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
  rw[ih (by omega:m≤n)]
  ring
def row (d r:ℕ) (i:Fin (d+(d-1))):=2*r-1-i.val
def col (d r:ℕ) (j:Fin (d+(d-1))):ℕ:=
 j.addCases (fun x:Fin d=>r-x.val) (fun x:Fin (d-1)=>r-1-x.val)
theorem slope (h:r≤d):(∑i,row d r i)=(∑j,col d r j)+r*(r-1):=by
 apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
 unfold row col
 conv_rhs=>
  arg 2
  arg 1
  rw[Fin.sum_univ_add]
 simp only[Fin.addCases_left,Fin.addCases_right]
 rw[Nat.mul_add,Nat.mul_add,taper h,taper (show r-1≤d-1 by omega),
  taper (show 2*r-1≤d+(d-1) by omega)]
 rcases r with _|r
 · decide
 rw[Nat.succ_sub_one,show 2*(r+1)-1=2*r+1 by omega]
 ring
theorem det_order {A:Matrix (Fin n) (Fin n) (Polynomial k)}
  (u v:Fin n→ℕ)
  (hw:∀i j,A i j≠0→u i≤v j+2*rootMultiplicity α (A i j))
  (hh:2*e+∑j,v j≤ ∑i,u i):
  (Polynomial.X-C α)^e∣A.det:=by
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 by_cases hz: ∏j,A (σ j) j=0
 · rw[hz];exact dvd_zero _
 have h:=sum_le_sum (s:=univ) (fun j hj=>hw (σ j) j (fun he=>hz (prod_eq_zero hj he)))
 rw[Equiv.sum_comp σ u,sum_add_distrib,←mul_sum] at h
 refine(pow_dvd_pow _ (by omega:e≤∑j,rootMultiplicity α (A (σ j) j))).trans ?_
 rw[←prod_pow_eq_pow_sum]
 exact prod_dvd_prod_of_dvd _ _ (fun j _=>pow_rootMultiplicity_dvd _ _)
theorem energy_identity (h:x≤y) (h':y≤2*x):
  (2*x-y)*(2*x-y-1)+y*(y-1)=2*(x*(x-1)+(y-x)^2):=by
 have add (t:ℕ):t*(t-1)+t=t*t:=by
  cases t with
  | zero=>rfl
  | succ t=>rw[Nat.succ_sub_one];ring
 have hm:=Nat.sub_add_cancel h'
 have hn:=Nat.sub_add_cancel h
 nlinarith [add (2*x-y),add y,add x,congrArg (fun t:ℕ=>t*t) hm,
  congrArg (fun t:ℕ=>t*t) hn,congrArg (fun t:ℕ=>t*y) hm,
  congrArg (fun t:ℕ=>t*x) hn]
def energy (α β:k) (P:Biv k):ℕ:=
 let x:=level α β 1 P
 x*(x-1)+(level α β 2 P-x)^2
theorem energy_dvd (hp:Irreducible P) (hd:0<P.natDegree) (α β:k):
  (Polynomial.X-C α)^energy α β P∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let r:=2*x-y
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hy:y≤d:=level_cap hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   (r-i)+(y-i)≤2*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 2
  unfold r
  omega
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 unfold res
 refine det_order (fun i=>row d r i+row d y i) (fun j=>col d r j+col d y j) ?_ ?_
 · intro i j
   unfold sylvester row col
   rw[Matrix.of_apply]
   induction j using Fin.addCases with
   | left j=>
    rw[Fin.addCases_left,Fin.addCases_left,Fin.addCases_left]
    split
    next hj=>
     rw[coeff_derivative]
     intro hn
     have h:=hc _ (left_ne_zero_of_mul hn)
     have ht:=(le_rootMultiplicity_iff hn).mpr
      (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
   | right j=>
    rw[Fin.addCases_right,Fin.addCases_right,Fin.addCases_right]
    split
    next hj=>
     intro hn
     have h:=hc _ hn
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
 rw[sum_add_distrib,sum_add_distrib,slope hr,slope hy]
 have he:r*(r-1)+y*(y-1)=2*energy α β P:=energy_identity hs.1 hs.2
 rw[←he]
 exact le_of_eq (by ac_rfl)
variable (K:Type) [Field K] [Algebra (Polynomial k) K] [IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
local notation "φ" => algebraMap (Polynomial k) K
include K in
theorem resultant_ne (hp:Irreducible P) (hd:0<P.natDegree)
  (hu:P.natDegree<2130706433):res P P.natDegree≠0:=by
 have hi:Function.Injective φ:=IsFractionRing.injective _ _
 have hm:=((prim hp hd).irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hp
 have hc:=Aster71.Pool.derivative_regular hm (by rw[natDegree_map_eq_of_injective hi];exact hu)
 intro he
 have hx:=Aster71.Pool.resultant_long hm.ne_zero (natDegree_derivative_le _) hc
 rw[derivative_map,natDegree_map_eq_of_injective hi,resultant_map_map] at hx
 exact hx (by unfold res at he;rw[he,map_zero])
variable {ι:Type} [Fintype ι] {pin msg:ι→k}
include K in
theorem energy_bound (hi:Function.Injective pin) (hp:Irreducible P)
  (hd:0<P.natDegree) (hu:P.natDegree<2130706433) (D:ℕ) (msg:ι→k):
  (∑i,energy (pin i) (msg i) P)+D*(P.natDegree*P.natDegree) ≤
   (P.natDegree+(P.natDegree-1))*height D P:=by
 have hn:=resultant_ne K hp hd hu
 have h₁:=sum_le_sum (s:=univ) fun i _=>
  (le_rootMultiplicity_iff hn).mpr (energy_dvd hp hd (pin i) (msg i))
 exact(Nat.add_le_add_right (h₁.trans (Scalar7109.Discs.total hi hn)) _).trans (high hp.ne_zero rfl hd D)
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{k:Type} [Field k]{H:Form k}{ν:Shape}{u D:ℕ}
/-- The coefficient of a fixed derivative multi-index, keeping the zeroth coordinate. -/
def fiber(H:Form k)(ν:Shape):Biv k:=
 ∑i∈range (H.totalDegree+1),Polynomial.monomial i
  (H.coeff (ν+Finsupp.single 0 i))
theorem degree_index(ν:Shape)(i:ℕ):
  (ν+Finsupp.single 0 i).degree=ν.degree+i:=by
 rw[deg_eq,deg_eq ν]
 simp[Finsupp.add_apply,Finsupp.single_apply]
 omega
theorem fiber_coeff(H:Form k)(ν:Shape)(r:ℕ):
  (fiber H ν).coeff r=H.coeff (ν+Finsupp.single 0 r):=by
 change (lcoeff (Polynomial k) r) (fiber H ν)=_
 rw[fiber,map_sum]
 simp only[lcoeff_apply,Polynomial.coeff_monomial,Finsupp.single_apply]
 rw[sum_ite_eq']
 split
 · rfl
 next h=>
  symm
  apply MvPolynomial.notMem_support_iff.mp
  intro hx
  have hh:=MvPolynomial.le_totalDegree hx
  change (ν+Finsupp.single 0 r).degree≤H.totalDegree at hh
  rw[degree_index] at hh
  exact h (mem_range.mpr (by omega))
theorem fiber_degree(h:fiber H ν≠0):
  (fiber H ν).natDegree+ν.degree≤H.totalDegree:=by
 have hn:=leadingCoeff_ne_zero.mpr h
 rw[←coeff_natDegree,fiber_coeff] at hn
 have he:=MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
 change (ν+Finsupp.single 0 (fiber H ν).natDegree).degree≤H.totalDegree at he
 rwa[degree_index,add_comm] at he
theorem fiber_height(h:fiber H ν≠0)(D:ℕ):
  height D (fiber H ν)+D*ν.degree≤altitude D H:=by
 obtain⟨i,hi,he⟩:=(fiber H ν).support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr h)
  (fun i=>((fiber H ν).coeff i).natDegree+D*i)
 unfold height
 rw[he,fiber_coeff]
 rw[Polynomial.mem_support_iff,fiber_coeff] at hi
 have hw:=Raw.ceiling D H _ (MvPolynomial.mem_support_iff.mpr hi)
 rw[degree_index,Nat.mul_add] at hw
 omega
theorem erase_ne{x:Shape}(hx:x∈H.support):
  fiber H (x.erase 0)≠0:=by
 intro hz
 have h:=fiber_coeff H (x.erase 0) (x 0)
 rw[hz,coeff_zero,add_comm,Finsupp.single_add_erase] at h
 exact MvPolynomial.mem_support_iff.mp hx h.symm
theorem max_index(hn:H≠0)(hi:Raw.index H=u):
  ∃ν:Shape,ν 0=0∧ord ν=u∧fiber H ν≠0:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hn) ord
 have ht:ord x=u:=he.symm.trans hi
 refine⟨x.erase 0,Finsupp.erase_same ..,?_,erase_ne hx⟩
 simpa[ord_eq] using ht
theorem quadratic_six(hi:Raw.index H=6)(hy:H.degreeOf 3=2):
  ∃ν:Shape,ν 0=0∧ord ν=6∧ν.degree=2∧fiber H ν≠0:=by
 have hn:H≠0:=fun he=>by simp[he] at hy
 obtain⟨x,hx,hm⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hn)
  (fun x=>x 3)
 rw[MvPolynomial.degreeOf_eq_sup,hm] at hy
 have ht:ord x≤6:=(Finset.le_sup (f:=ord) hx).trans_eq hi
 rw[ord_eq] at ht
 refine⟨x.erase 0,Finsupp.erase_same ..,?_,?_,erase_ne hx⟩
 · simp[ord_eq];omega
 · simp[deg_eq];omega
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d r s D z₀ e x y q i:ℕ}
 {P Q:Biv k}{α β:k}
def mid(α β:k)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i}
theorem mid_le(h:(taylor (C β) P).coeff i≠0)(α:k):
  mid α β P≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=
 Nat.sInf_le ⟨i,h,rfl⟩
theorem mid_attain(hp:P≠0)(α β:k):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   mid α β P=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i})
 exact⟨_,_,hi,rfl⟩
theorem mid_mul(hp:P≠0)(hq:Q≠0)(α β:k):
  mid α β (P*Q)≤ mid α β P+mid α β Q:=by
 obtain⟨i,hi,he⟩:=mid_attain hp α β
 obtain⟨j,hj,hf⟩:=mid_attain hq α β
 have hl:low (localGauge α 3) 2 (taylor (C β) P*taylor (C β) Q)
   (mid α β (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[localGauge]
  exact_mod_cast mid_le hb α
 have hx:=split_low _ _ hl i j hi hj
 simp only[localGauge] at hx
 omega
theorem mid_shape(hp:P≠0)(α β:k):
  level α β 1 P+level α β 2 P≤mid α β P ∧
  mid α β P≤3*level α β 1 P∧mid α β P≤2*level α β 2 P:=by
 obtain⟨i,hi,he⟩:=mid_attain hp α β
 obtain⟨j,hj,hj'⟩:=attained hp α β 1
 obtain⟨l,hl,hl'⟩:=attained hp α β 2
 have h₁:=level_le hi α 1
 have h₂:=level_le hi α 2
 have h₃:=mid_le hj α
 have h₄:=mid_le hl α
 omega
theorem order_six{A:Matrix (Fin n) (Fin n) (Polynomial k)}
  (u v:Fin n→ℕ)
  (hw:∀i j,A i j≠0→u i≤v j+6*rootMultiplicity α (A i j))
  (hh:6*e+∑j,v j≤ ∑i,u i):
  (Polynomial.X-C α)^e∣A.det:=by
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 by_cases hz: ∏j,A (σ j) j=0
 · rw[hz];exact dvd_zero _
 have h:=sum_le_sum (s:=univ) (fun j hj=>hw (σ j) j (fun he=>hz (prod_eq_zero hj he)))
 rw[Equiv.sum_comp σ u,sum_add_distrib,←mul_sum] at h
 refine(pow_dvd_pow _ (by omega:e≤∑j,rootMultiplicity α (A (σ j) j))).trans ?_
 rw[←prod_pow_eq_pow_sum]
 exact prod_dvd_prod_of_dvd _ _ (fun j _=>pow_rootMultiplicity_dvd _ _)
def density(x y q:ℕ):=x*(x-1)+(y-x)^2+(q-(x+y))^2
theorem triad_identity(h:x≤y)(h₀:x+y≤q)
  (h₁:q≤3*x)(h₂:q≤2*y)
  (hr:r=3*x-q)(hs:s=2*q-3*y):
  2*(r*(r-1))+s*(s-1)+3*(y*(y-1))=6*density x y q:=by
 have add (t:ℕ):t*(t-1)+t=t*t:=by
  cases t with
  | zero=>rfl
  | succ t=>rw[Nat.succ_sub_one];ring
 have hr':r+q=3*x:=by omega
 have hs':s+3*y=2*q:=by omega
 have hq':q-(x+y)+(x+y)=q:=by omega
 have hy':y-x+x=y:=by omega
 unfold density
 nlinarith only[add r,add s,add x,add y,hr',hs',hq',hy',
  congrArg (fun t:ℕ=>t*t) hr',congrArg (fun t:ℕ=>t*t) hs',
  congrArg (fun t:ℕ=>t*t) hq',congrArg (fun t:ℕ=>t*t) hy',
  congrArg (fun t:ℕ=>t*q) hr',congrArg (fun t:ℕ=>t*y) hs',
  congrArg (fun t:ℕ=>t*(x+y)) hq',congrArg (fun t:ℕ=>t*x) hy']
def load(α β:k)(P:Biv k):=density (level α β 1 P) (level α β 2 P) (mid α β P)
theorem load_dvd(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^load α β P∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let r:=3*x-q
 let s:=2*q-3*y
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=mid_shape hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hy:y≤d:=level_cap hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hs':s≤d:=by unfold s;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   2*(r-i)+(s-i)+3*(y-i)≤6*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 2
  have h₃:q≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=mid_le h α
  unfold r s
  omega
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 unfold res
 refine order_six (fun i=>2*row d r i+row d s i+3*row d y i) (fun j=>2*col d r j+col d s j+3*col d y j) ?_ ?_
 · intro i j
   unfold sylvester row col
   rw[Matrix.of_apply]
   induction j using Fin.addCases with
   | left j=>
    rw[Fin.addCases_left,Fin.addCases_left,Fin.addCases_left,Fin.addCases_left]
    split
    next hj=>
     rw[coeff_derivative]
     intro hn
     have h:=hc _ (left_ne_zero_of_mul hn)
     have ht:=(le_rootMultiplicity_iff hn).mpr
      (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
   | right j=>
    rw[Fin.addCases_right,Fin.addCases_right,Fin.addCases_right,Fin.addCases_right]
    split
    next hj=>
     intro hn
     have h:=hc _ hn
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
 simp only[sum_add_distrib,←mul_sum]
 rw[slope hr,slope hs',slope hy]
 have he:2*(r*(r-1))+s*(s-1)+3*(y*(y-1))=6*load α β P:=
  triad_identity hs.1 hv.1 hv.2.1 hv.2.2 rfl rfl
 rw[←he]
 exact le_of_eq (by ring)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem load_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)(D:ℕ)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)+D*(P.natDegree*P.natDegree) ≤
   (P.natDegree+(P.natDegree-1))*height D P:=by
 have hn:=resultant_ne K hp hd hu
 have h₁:=sum_le_sum (s:=univ) fun i _=>
  (le_rootMultiplicity_iff hn).mpr (load_dvd hp hd (pin i) (msg i))
 exact(Nat.add_le_add_right (h₁.trans (Scalar7109.Discs.total hi hn)) _).trans (high hp.ne_zero rfl hd D)
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable {k:Type} [Field k] {d D e:ℕ} {P:Biv k}
def lastRow (hd:0<d):Fin (d+(d-1)):=⟨d+(d-1)-1,by omega⟩
theorem topdiv (h:P.natDegree=d) (hd:0<d) (j:Fin (d+(d-1))):
  P.leadingCoeff∣sylvester P (derivative P) d (d-1) (lastRow hd) j:=by
 unfold sylvester
 rw[Matrix.of_apply]
 induction j using Fin.addCases with
 | left j=>
  rw[Fin.addCases_left]
  split
  next hj=>
   rw[coeff_derivative]
   by_cases he:(lastRow hd).val-j.val+1=P.natDegree
   · rw[he,coeff_natDegree]
     exact dvd_mul_right ..
   rw[coeff_eq_zero_of_natDegree_lt (by simp only[lastRow] at *;omega),zero_mul]
   exact dvd_zero _
  exact dvd_zero _
 | right j=>
  rw[Fin.addCases_right]
  split
  next hj=>
   by_cases he:(lastRow hd).val-j.val=P.natDegree
   · rw[he,coeff_natDegree]
   rw[coeff_eq_zero_of_natDegree_lt (by simp only[lastRow] at *;omega)]
   exact dvd_zero _
  exact dvd_zero _
theorem lc_dvd (P:Biv k) (hd:0<P.natDegree):
  P.leadingCoeff∣res P P.natDegree:=by
 unfold res resultant
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 obtain⟨j,hj⟩:=σ.surjective (lastRow hd)
 exact dvd_trans (show P.leadingCoeff ∣
   sylvester P (derivative P) P.natDegree (P.natDegree-1) (σ j) j by
    rw[hj];exact topdiv rfl hd j) (dvd_prod_of_mem _ (mem_univ j))
theorem lc_cost (hp:P≠0) (hd:P.natDegree=d) (hd':0<d)
  (he:height D P=D*d+e):
  (res P d).natDegree≤D*d*(d-1)+(2*d-2)*e+P.leadingCoeff.natDegree:=by
 let z₀:=height D P
 have hZ:D≤z₀:=by
  unfold z₀
  rw[he]
  exact(Nat.le_mul_of_pos_right _ hd').trans (Nat.le_add_right ..)
 have hle:∀i,P.coeff i≠0→(P.coeff i).natDegree+D*i≤z₀:=
  height_le.mp le_rfl
 have h₀:P.leadingCoeff.natDegree≤e:=by
  have h:=hle P.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
  rw[coeff_natDegree,hd] at h
  omega
 let r (i:Fin (d+(d-1))):=D*i.val
 let c (j:Fin (d+(d-1))):ℕ:=j.addCases
  (fun x:Fin d=>z₀-D+D*x.val) (fun x:Fin (d-1)=>z₀+D*x.val)
 have eq:(∑j,c j)+D*(d*d)=(d+(d-1))*z₀+∑i,r i:=by
  unfold c r
  rw[Fin.sum_univ_add,Fin.sum_univ_add]
  simp only[Fin.addCases_left,Fin.addCases_right,Fin.coe_castAdd,Fin.val_natAdd,
   Nat.mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  obtain⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd'.ne'
  obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le hZ
  rw[hq,Nat.add_sub_cancel_left,Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring
 let adj (i:Fin (d+(d-1))):=if i=lastRow hd' then e-P.leadingCoeff.natDegree else 0
 have cost (i:Fin (d+(d-1))) (j:ℕ) (hj:i=lastRow hd'→d≤j)
   (hl:P.coeff j≠0):(P.coeff j).natDegree+D*j+adj i≤z₀:=by
  unfold adj
  split
  next hi=>
   have heq:j=P.natDegree:=le_antisymm (le_natDegree_of_ne_zero hl) (hd.trans_le (hj hi))
   rw[heq,coeff_natDegree,hd]
   omega
  rw[add_zero]
  exact hle _ hl
 apply det_high (fun i=>r i+adj i) c
 · intro i j
   unfold sylvester r c
   rw[Matrix.of_apply]
   induction j using Fin.addCases with
   | left j=>
    rw[Fin.addCases_left,Fin.addCases_left]
    split
    next hj=>
     rw[coeff_derivative]
     intro hn
     have hc:=cost i _ (by intro h;subst i;unfold lastRow;simp;omega)
      (left_ne_zero_of_mul hn)
     refine(Nat.add_le_add_right (natDegree_mul_le ..) _).trans ?_
     rw[←Nat.cast_succ,natDegree_natCast,add_zero]
     rw[Nat.mul_succ,Nat.mul_sub] at hc
     have:=Nat.mul_le_mul_left D hj.1
     omega
    exact fun hn=>(hn rfl).elim
   | right j=>
    rw[Fin.addCases_right,Fin.addCases_right]
    split
    next hj=>
     intro hn
     have hc:=cost i _ (by intro h;subst i;unfold lastRow;simp;omega) hn
     rw[Nat.mul_sub] at hc
     have:=Nat.mul_le_mul_left D hj.1
     omega
    exact fun hn=>(hn rfl).elim
 have heq:(d+(d-1))*z₀=D*(d*d)+D*d*(d-1)+(2*d-2)*e+e:=by
  unfold z₀
  rw[he]
  obtain⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd'.ne'
  rw[Nat.succ_sub_one,Nat.succ_eq_add_one,show 2*(d+1)-2=2*d by omega]
  ring
 have sum:(∑i,adj i)=e-P.leadingCoeff.natDegree:=by simp[adj]
 rw[sum_add_distrib,sum]
 omega
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d D e:ℕ}{P:Biv k}
theorem no_order(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  level α β 2 P=P.natDegree→ rootMultiplicity α P.leadingCoeff=0:=by
 intro h
 by_contra! hh
 have hdv:C (Polynomial.X-C α)∣taylor (C β) P:=by
  apply(C_dvd_iff_dvd_coeff ..).mpr
  intro i
  by_cases he:(taylor (C β) P).coeff i=0
  · rw[he];exact dvd_zero _
  have hi:i≤P.natDegree:=by
   rw[←natDegree_taylor P (C β)]
   exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
  have hx:=level_le he α 2
  by_cases hd':i=P.natDegree
  · have ht:(taylor (C β) P).coeff i=P.leadingCoeff:=by
     rw[hd',←natDegree_taylor P (C β),coeff_natDegree,leadingCoeff_taylor]
    rw[ht]
    have hz:=(le_rootMultiplicity_iff (a:=α) (n:=1) (leadingCoeff_ne_zero.mpr hp.ne_zero)).mp (by omega)
    rwa[pow_one] at hz
  have he':=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rwa[pow_one] at he'
 obtain⟨R,hR⟩:=hdv
 have hx:C (Polynomial.X-C α)∣P:=by
  refine⟨taylor (-C β) R,?_⟩
  have ht:=congrArg (taylor (-C β)) hR
  rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
 rw[natDegree_X_sub_C] at hh
 omega
theorem extra{α β:k}{r t y:ℕ}(hd:0<d)(hp:Irreducible P)
  (he:P.natDegree=d)(hy:y=level α β 2 P)(hr:r≤y)(ht:t≤y)
  (hu:y≤d)(j:Fin (d+(d-1)))
  (hn:sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) (lastRow hd) j≠0):
  2*row d r (lastRow hd)+row d t (lastRow hd)+3*row d y (lastRow hd)
   +6*rootMultiplicity α P.leadingCoeff ≤
   2*col d r j+col d t j+3*col d y j+
   6*rootMultiplicity α (sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1)
    (lastRow hd) j)∨rootMultiplicity α P.leadingCoeff=0:=by
 by_cases h:y=d
 · right
   exact no_order hp (by omega) α β (by omega)
 left
 have hm:(taylor (C β) P).natDegree=d:=(natDegree_taylor ..).trans he
 have hy':=topdiv hm hd j
 rw[leadingCoeff_taylor] at hy'
 have hc:=(le_rootMultiplicity_iff (a:=α) hn).mpr ((pow_rootMultiplicity_dvd ..).trans hy')
 simp only[lastRow,row] at *
 omega
theorem order_adjust{α β:k}{r t y:ℕ}(hd:0<d)(hp:Irreducible P)
  (he:P.natDegree=d)(hy:y=level α β 2 P)(hr:r≤y)(ht:t≤y)
  (hu:y≤d)
  (hw:∀i j,sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) i j≠0 →
   2*row d r i+row d t i+3*row d y i≤
   2*col d r j+col d t j+3*col d y j+
   6*rootMultiplicity α (sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1) i j))
  (hh:6*e+∑j,(2*col d r j+col d t j+3*col d y j) ≤
    ∑i,(2*row d r i+row d t i+3*row d y i)):
  (Polynomial.X-C α)^(e+rootMultiplicity α P.leadingCoeff)∣res (taylor (C β) P) d:=by
 let w (i:Fin (d+(d-1))):=if i=lastRow hd then 6*rootMultiplicity α P.leadingCoeff else 0
 refine order_six (A:=sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1))
  (fun i=>2*row d r i+row d t i+3*row d y i+w i)
  (fun j=>2*col d r j+col d t j+3*col d y j) ?_ ?_
 · intro i j hn
   have hx:=hw i j hn
   unfold w
   split
   next hi=>
    subst i
    rcases extra hd hp he hy hr ht hu j hn with hh | hz
    · exact hh
    rw[hz,mul_zero,add_zero]
    exact hx
   rw[add_zero]
   exact hx
 have hs: ∑i,w i=6*rootMultiplicity α P.leadingCoeff:=by simp[w]
 conv_rhs=>rw[sum_add_distrib,hs]
 omega
theorem tight_dvd(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^(load α β P+rootMultiplicity α P.leadingCoeff)∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let r:=3*x-q
 let s:=2*q-3*y
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=mid_shape hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hy:y≤d:=level_cap hp hd α β
 have hr:r≤d:=by unfold r;omega
 have hs':s≤d:=by unfold s;omega
 have hc (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   2*(r-i)+(s-i)+3*(y-i)≤6*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have h₁:x≤1*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 1
  have h₂:y≤2*rootMultiplicity α ((taylor (C β) P).coeff i)+i:=level_le h α 2
  have h₃:q≤3*rootMultiplicity α ((taylor (C β) P).coeff i)+2*i:=mid_le h α
  unfold r s
  omega
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 refine order_adjust (r:=r) (t:=s) hd hp rfl (show y=level α β 2 P from rfl)
  (by unfold r;omega) (by unfold s;omega) hy ?_ ?_
 · intro i j
   unfold sylvester row col
   rw[Matrix.of_apply]
   induction j using Fin.addCases with
   | left j=>
    rw[Fin.addCases_left,Fin.addCases_left,Fin.addCases_left,Fin.addCases_left]
    split
    next hj=>
     rw[coeff_derivative]
     intro hn
     have h:=hc _ (left_ne_zero_of_mul hn)
     have ht:=(le_rootMultiplicity_iff hn).mpr
      (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
   | right j=>
    rw[Fin.addCases_right,Fin.addCases_right,Fin.addCases_right,Fin.addCases_right]
    split
    next hj=>
     intro hn
     have h:=hc _ hn
     have:=hj.1
     omega
    exact fun hn=>(hn rfl).elim
 simp only[sum_add_distrib,←mul_sum]
 rw[slope hr,slope hs',slope hy]
 have he:2*(r*(r-1))+s*(s-1)+3*(y*(y-1))=6*load α β P:=
  triad_identity hs.1 hv.1 hv.2.1 hv.2.2 rfl rfl
 rw[←he]
 exact le_of_eq (by ring)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem disc_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)≤D*P.natDegree*(P.natDegree-1)+(2*P.natDegree-2)*e:=by
 have hn:=resultant_ne K hp hd hu
 have h:=lc_cost hp.ne_zero rfl hd he
 obtain⟨G,hG⟩:=lc_dvd P hd
 rw[hG] at hn h
 rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 have hw (i:ι):load (pin i) (msg i) P≤rootMultiplicity (pin i) G:=by
  have hh:=tight_dvd hp hd (pin i) (msg i)
  rw[hG] at hh
  have hs:=(le_rootMultiplicity_iff hn).mpr hh
  rw[rootMultiplicity_mul hn] at hs
  omega
 exact(sum_le_sum (s:=univ) (fun i _=>hw i)).trans
  ((Scalar7109.Discs.total hi (right_ne_zero_of_mul hn)).trans (by omega))
end Aster71.Disc18.Triad18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d r s D z₀ e x y q i:ℕ}
 {P Q:Biv k}{α β:k}
def narrow(α β:k)(P:Biv k):=
 sInf {n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i}
theorem narrow_le(h:(taylor (C β) P).coeff i≠0)(α:k):
  narrow α β P≤4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i:=
 Nat.sInf_le ⟨i,h,rfl⟩
theorem narrow_attain(hp:P≠0)(α β:k):
  ∃i,(taylor (C β) P).coeff i≠0 ∧
   narrow α β P=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i:=by
 have hi:(taylor (C β) P).coeff (taylor (C β) P).natDegree≠0:=by
  rw[coeff_natDegree,leadingCoeff_taylor]
  exact leadingCoeff_ne_zero.mpr hp
 apply Nat.sInf_mem (s:={n:ℕ | ∃i,(taylor (C β) P).coeff i≠0 ∧
  n=4*rootMultiplicity α ((taylor (C β) P).coeff i)+3*i})
 exact⟨_,_,hi,rfl⟩
theorem narrow_mul(hp:P≠0)(hq:Q≠0)(α β:k):
  narrow α β (P*Q)≤narrow α β P+narrow α β Q:=by
 obtain⟨i,hi,he⟩:=narrow_attain hp α β
 obtain⟨j,hj,hf⟩:=narrow_attain hq α β
 have hl:low (localGauge α 4) 3 (taylor (C β) P*taylor (C β) Q)
   (narrow α β (P*Q)):=by
  rw[←taylor_mul]
  intro b hb
  simp only[localGauge]
  exact_mod_cast narrow_le hb α
 have hx:=split_low _ _ hl i j hi hj
 simp only[localGauge] at hx
 omega
theorem shape(hp:P≠0)(α β:k):
  let x:=level α β 1 P
  let y:=level α β 2 P
  let q:=mid α β P
  let t:=level α β 3 P
  let s:=narrow α β P
  let z:=level α β 4 P
  x+q≤s∧s≤4*x∧s+y≤2*q∧y≤t∧q+t≤3*y∧t≤z∧z+y≤2*t:=by
 obtain⟨i,hi,he⟩:=attained hp α β 1
 obtain⟨j,hj,hf⟩:=attained hp α β 2
 obtain⟨r,hr,hg⟩:=mid_attain hp α β
 obtain⟨s,hs,hh⟩:=narrow_attain hp α β
 obtain⟨l,hl,hm⟩:=attained hp α β 3
 obtain⟨v,hv,hn⟩:=attained hp α β 4
 have:=level_le hs α 1
 have:=mid_le hs α
 have:=narrow_le hi α
 have:=narrow_le hr α
 have:=level_le hr α 2
 have:=level_le hl α 2
 have:=level_le hl α 4
 have:=mid_le hj α
 have:=level_le hj α 3
 have:=level_le hv α 3
 dsimp only
 omega
theorem full_cap(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  level α β 4 P≤P.natDegree:=by
 by_contra! h
 have hdv:C (Polynomial.X-C α)∣taylor (C β) P:=by
  apply(C_dvd_iff_dvd_coeff ..).mpr
  intro i
  by_cases he:(taylor (C β) P).coeff i=0
  · rw[he];exact dvd_zero _
  have hi:i≤P.natDegree:=by
   rw[←natDegree_taylor P (C β)]
   exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
  have hx:=level_le he α 4
  have he':=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rwa[pow_one] at he'
 obtain⟨R,hR⟩:=hdv
 have hx:C (Polynomial.X-C α)∣P:=by
  refine⟨taylor (-C β) R,?_⟩
  have ht:=congrArg (taylor (-C β)) hR
  rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
 rw[natDegree_X_sub_C] at hh
 omega
theorem root_clear(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  level α β 4 P=P.natDegree→ rootMultiplicity α P.leadingCoeff=0:=by
 intro h
 by_contra! hh
 have hdv:C (Polynomial.X-C α)∣taylor (C β) P:=by
  apply(C_dvd_iff_dvd_coeff ..).mpr
  intro i
  by_cases he:(taylor (C β) P).coeff i=0
  · rw[he];exact dvd_zero _
  have hi:i≤P.natDegree:=by
   rw[←natDegree_taylor P (C β)]
   exact le_of_not_gt (fun h=>he (coeff_eq_zero_of_natDegree_lt h))
  have hx:=level_le he α 4
  by_cases hd':i=P.natDegree
  · have ht:(taylor (C β) P).coeff i=P.leadingCoeff:=by
     rw[hd',←natDegree_taylor P (C β),coeff_natDegree,leadingCoeff_taylor]
    rw[ht]
    have hz:=(le_rootMultiplicity_iff (a:=α) (n:=1) (leadingCoeff_ne_zero.mpr hp.ne_zero)).mp (by omega)
    rwa[pow_one] at hz
  have he':=(le_rootMultiplicity_iff (a:=α) (n:=1) he).mp (by omega)
  rwa[pow_one] at he'
 obtain⟨R,hR⟩:=hdv
 have hx:C (Polynomial.X-C α)∣P:=by
  refine⟨taylor (-C β) R,?_⟩
  have ht:=congrArg (taylor (-C β)) hR
  rwa[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at ht
 have hh:=natDegree_eq_zero_of_isUnit ((isPrimitive_iff_isUnit_of_C_dvd.mp (prim hp hd)) _ hx)
 rw[natDegree_X_sub_C] at hh
 omega
theorem order_twelve{A:Matrix (Fin n) (Fin n) (Polynomial k)}
  (u v:Fin n→ℕ)
  (hw:∀i j,A i j≠0→u i≤v j+12*rootMultiplicity α (A i j))
  (hh:12*e+∑j,v j≤ ∑i,u i):
  (Polynomial.X-C α)^e∣A.det:=by
 rw[Matrix.det_apply']
 refine dvd_sum fun σ _=>dvd_mul_of_dvd_right ?_ _
 by_cases hz: ∏j,A (σ j) j=0
 · rw[hz];exact dvd_zero _
 have h:=sum_le_sum (s:=univ) (fun j hj=>hw (σ j) j (fun he=>hz (prod_eq_zero hj he)))
 rw[Equiv.sum_comp σ u,sum_add_distrib,←mul_sum] at h
 refine(pow_dvd_pow _ (by omega:e≤∑j,rootMultiplicity α (A (σ j) j))).trans ?_
 rw[←prod_pow_eq_pow_sum]
 exact prod_dvd_prod_of_dvd _ _ (fun j _=>pow_rootMultiplicity_dvd _ _)
def density(x y q t s z:ℕ):=
 Triad18.density x y q+(s-(x+q))^2+(t-y)^2+(z-t)^2
def load(α β:k)(P:Biv k):=
 density (level α β 1 P) (level α β 2 P) (mid α β P)
  (level α β 3 P) (narrow α β P) (level α β 4 P)
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d D e i j x y q t s z:ℕ}
 {P:Biv k}{α β:k}
private theorem square(r:ℕ):r*(r-1)+r=r*r:=by
 cases r with
 | zero=>rfl
 | succ r=>rw[Nat.succ_sub_one];ring
private theorem splitA(a v:ℕ):
  3*(a*(a-1))+(a+4*v)*(a+4*v-1)=4*((a+v)*(a+v-1))+12*v^2:=by
 nlinarith only[square a,square (a+4*v),square (a+v)]
private theorem splitB(a v:ℕ):
  2*(a*(a-1))+4*((a+3*v)*(a+3*v-1))=6*((a+2*v)*(a+2*v-1))+12*v^2:=by
 nlinarith only[square a,square (a+3*v),square (a+2*v)]
theorem full_identity(h:x≤y)(h₀:x+y≤q)
  (h₁:q≤3*x)(h₂:q≤2*y)(h₃:x+q≤s)
  (h₄:s≤4*x)(h₅:s+y≤2*q)(h₆:y≤t)
  (h₇:q+t≤3*y)(h₈:t≤z)(h₉:z+y≤2*t)
  (a b c d f g:ℕ)(ha:a=4*x-s)(hb:b=3*s-4*q)
  (hc:c=2*q-3*y)(hd:d=3*y-2*t)(hf:f=4*t-3*z)(hg:g=z):
  3*(a*(a-1))+b*(b-1)+2*(c*(c-1))+2*(d*(d-1))+f*(f-1)+3*(g*(g-1))=
   12*density x y q t s z:=by
 have ha':=splitA a (s-(x+q))
 rw[show a+4*(s-(x+q))=b by omega,show a+(s-(x+q))=3*x-q by omega] at ha'
 have hb':=splitB d (t-y)
 rw[show d+3*(t-y)=t by omega,show d+2*(t-y)=y by omega] at hb'
 have hv (a v:ℕ):
   a*(a-1)+3*((a+4*v)*(a+4*v-1))=4*((a+3*v)*(a+3*v-1))+12*v^2:=by
  nlinarith only[square a,square (a+4*v),square (a+3*v)]
 have hc':=hv f (z-t)
 rw[show f+4*(z-t)=g by omega,show f+3*(z-t)=t by omega] at hc'
 have ht:=triad_identity h h₀ h₁ h₂ rfl hc
 unfold density
 omega
def mix(a b c d f g:ℕ):=3*a+b+2*c+2*d+f+3*g
theorem trimmed(i a b c d f g u:ℕ)
  (h₀:a≤b)(h₁:b≤c)(h₂:c≤d)(h₃:d≤f)(h₄:f≤g)
  (h₅:3*a+b+2*c+2*d+f+3*g≤12*(u+i))
  (h₆:b+2*c+2*d+f+3*g≤12*u+9*i)
  (h₇:2*c+2*d+f+3*g≤12*u+8*i)
  (h₈:2*d+f+3*g≤12*u+6*i)
  (h₉:f+3*g≤12*u+4*i)
  (h₁₀:3*g≤12*u+3*i):
  mix (a-i) (b-i) (c-i) (d-i) (f-i) (g-i)≤12*u:=by
 unfold mix
 omega
end Aster71.Disc18.Hexa18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18.Hexa18
open Triad18 Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{n d D e i j x y q t s z:ℕ}
 {P:Biv k}{α β:k}
theorem mix_steps(a b c f g h s i j:ℕ)
  (hi:j≤ i)(hs:mix (a-(i-j+s)) (b-(i-j+s)) (c-(i-j+s))
   (f-(i-j+s)) (g-(i-j+s)) (h-(i-j+s))≤12*x):
  mix (2*a-1-i) (2*b-1-i) (2*c-1-i) (2*f-1-i) (2*g-1-i) (2*h-1-i) ≤
   mix (a+s-1-j) (b+s-1-j) (c+s-1-j) (f+s-1-j) (g+s-1-j) (h+s-1-j)+12*x:=by
 have unit (a:ℕ):2*a-1-i≤a+s-1-j+(a-(i-j+s)):=by omega
 have:=unit a
 have:=unit b
 have:=unit c
 have:=unit f
 have:=unit g
 have:=unit h
 unfold mix at hs ⊢
 omega
theorem mix_last(a b c f g h:ℕ)(h0:0<d)(ha:a≤h)(hb:b≤h)
  (hc:c≤h)(hf:f≤h)(hg:g≤h)(hh:h<d):
  mix (row d a (lastRow h0)) (row d b (lastRow h0)) (row d c (lastRow h0))
   (row d f (lastRow h0)) (row d g (lastRow h0)) (row d h (lastRow h0))=0:=by
 have hz (i:ℕ) (hi:i≤h):row d i (lastRow h0)=0:=by
  simp only[row,lastRow];omega
 rw[hz a ha,hz b hb,hz c hc,hz f hf,hz g hg,hz h le_rfl]
 rfl
theorem full_dvd(hp:Irreducible P)(hd:0<P.natDegree)(α β:k):
  (Polynomial.X-C α)^(load α β P+rootMultiplicity α P.leadingCoeff)∣res P P.natDegree:=by
 let d:=P.natDegree
 let x:=level α β 1 P
 let y:=level α β 2 P
 let q:=mid α β P
 let t:=level α β 3 P
 let s:=narrow α β P
 let z:=level α β 4 P
 let a:=4*x-s
 let b:=3*s-4*q
 let c:=2*q-3*y
 let f:=3*y-2*t
 let g:=4*t-3*z
 have hv:x+y≤q∧q≤3*x∧q≤2*y:=mid_shape hp.ne_zero α β
 have hs:x≤y∧y≤2*x:=level_shape hp.ne_zero α β
 have hk:x+q≤s∧s≤4*x∧s+y≤2*q∧y≤t∧q+t≤3*y∧t≤z∧z+y≤2*t:=
  shape hp.ne_zero α β
 have hz:z≤d:=full_cap hp hd α β
 have ha:a+s=4*x:=by unfold a;omega
 have hb:b+4*q=3*s:=by unfold b;omega
 have hc:c+3*y=2*q:=by unfold c;omega
 have hf:f+2*t=3*y:=by unfold f;omega
 have hg:g+3*z=4*t:=by unfold g;omega
 have step (i:ℕ) (h:(taylor (C β) P).coeff i≠0):
   mix (a-i) (b-i) (c-i) (f-i) (g-i) (z-i)
    ≤12*rootMultiplicity α ((taylor (C β) P).coeff i):=by
  have:=level_le h α 1
  have:=level_le h α 2
  have:=mid_le h α
  have:=narrow_le h α
  have:=level_le h α 3
  have:=level_le h α 4
  apply trimmed<;>omega
 let U i:=mix (row d a i) (row d b i) (row d c i) (row d f i) (row d g i) (row d z i)
 let V j:=mix (col d a j) (col d b j) (col d c j) (col d f j) (col d g j) (col d z j)
 let A:=sylvester (taylor (C β) P) (derivative (taylor (C β) P)) d (d-1)
 have ordinary (i j) (hn:A i j≠0):
   U i≤V j+12*rootMultiplicity α (A i j):=by
  unfold A sylvester at hn ⊢
  rw[Matrix.of_apply] at hn ⊢
  unfold U V row col
  induction j using Fin.addCases with
  | left j=>
   simp only[Fin.addCases_left] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    rw[coeff_derivative] at hn ⊢
    have h:=step _ (left_ne_zero_of_mul hn)
    have ht:=(le_rootMultiplicity_iff hn).mpr
     (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd _ α) _)
    have hw:=mix_steps a b c f g z 1 i.val j.val hj.1 h
    simp only[Nat.add_sub_cancel] at hw
    exact hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
   exact(hn rfl).elim
  | right j=>
   simp only[Fin.addCases_right] at hn ⊢
   split at hn
   next hj=>
    rw[if_pos hj]
    exact mix_steps a b c f g z 0 i.val j.val hj.1 (step _ hn)
   exact(hn rfl).elim
 let w (i:Fin (d+(d-1))):=if i=lastRow hd then 12*rootMultiplicity α P.leadingCoeff else 0
 rw[←Scalar7109.Discs.move (P:=P) rfl (C β)]
 refine order_twelve (A:=A) (fun i=>U i+w i) V ?_ ?_
 · intro i j hn
   have ho:=ordinary i j hn
   unfold w
   split
   next hi=>
    subst i
    by_cases he:z=d
    · rw[root_clear hp hd α β he,mul_zero,add_zero]
      exact ho
    have hu:U (lastRow hd)=0:=
     mix_last a b c f g z hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hm:(taylor (C β) P).natDegree=d:=natDegree_taylor ..
    have ht:=topdiv hm hd j
    rw[leadingCoeff_taylor] at ht
    have he':=(le_rootMultiplicity_iff (a:=α) hn).mpr ((pow_rootMultiplicity_dvd ..).trans ht)
    rw[hu,zero_add]
    exact(Nat.mul_le_mul_left _ he').trans (Nat.le_add_left ..)
   rw[add_zero]
   exact ho
 have ht: ∑i,w i=12*rootMultiplicity α P.leadingCoeff:=by simp[w]
 conv_rhs=>rw[sum_add_distrib,ht]
 unfold U V mix
 simp only[sum_add_distrib,←mul_sum]
 rw[slope (by omega:a≤d),slope (by omega:b≤d),slope (by omega:c≤d),
  slope (by omega:f≤d),slope (by omega:g≤d),slope hz]
 have he:3*(a*(a-1))+b*(b-1)+2*(c*(c-1))+2*(f*(f-1))+g*(g-1)+3*(z*(z-1))=
   12*load α β P:=full_identity hs.1 hv.1 hv.2.1 hv.2.2 hk.1 hk.2.1 hk.2.2.1
  hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 a b c f g z rfl rfl rfl rfl rfl rfl
 omega
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
variable{ι:Type} [Fintype ι]{pin msg:ι→k}
include K in
theorem six_bound(hi:Function.Injective pin)(hp:Irreducible P)
  (hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (he:height D P=D*P.natDegree+e)(msg:ι→k):
  (∑i,load (pin i) (msg i) P)≤D*P.natDegree*(P.natDegree-1)+(2*P.natDegree-2)*e:=by
 have hn:=resultant_ne K hp hd hu
 have h:=lc_cost hp.ne_zero rfl hd he
 obtain⟨G,hG⟩:=lc_dvd P hd
 rw[hG] at hn h
 rw[natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 have hw (i:ι):load (pin i) (msg i) P≤rootMultiplicity (pin i) G:=by
  have hh:=full_dvd hp hd (pin i) (msg i)
  rw[hG] at hh
  have hs:=(le_rootMultiplicity_iff hn).mpr hh
  rw[rootMultiplicity_mul hn] at hs
  omega
 exact(sum_le_sum (s:=univ) (fun i _=>hw i)).trans
  ((Scalar7109.Discs.total hi (right_ne_zero_of_mul hn)).trans (by omega))
end Aster71.Disc18.Hexa18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def dues(pin msg:ι→k)(a b:ℕ)(P:Biv k):ℕ:=
 ∑i,(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P)
theorem dues_mul(hp:P≠0)(hq:Q≠0)(pin msg:ι→k)(a b:ℕ):
  dues pin msg a b (P*Q)≤dues pin msg a b P+dues pin msg a b Q:=by
 unfold dues
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro i _
 have h₁:=Nat.mul_le_mul_left a (level_mul hp hq (pin i) (msg i) 1)
 have h₂:=Nat.mul_le_mul_left b (level_mul hp hq (pin i) (msg i) 2)
 rw[mul_add] at h₁ h₂
 omega
theorem dues_scalar(hi:Function.Injective pin)(hp:P≠0)(hd:P.natDegree=0)
  (hcost:a+2*b≤w)(D:ℕ)(msg:ι→k):
  dues pin msg a b P≤w*height D P:=by
 have hh (i:ι):a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P ≤
   w*rootMultiplicity (pin i) P.leadingCoeff:=by
  let T:=taylor (C (msg i)) P
  have hc:T.coeff T.natDegree=P.leadingCoeff:=by rw[coeff_natDegree];exact leadingCoeff_taylor ..
  have ht:T.coeff T.natDegree≠0:=by rw[hc];exact leadingCoeff_ne_zero.mpr hp
  have h₁:=level_le ht (pin i) 1
  have h₂:=level_le ht (pin i) 2
  have he:T.natDegree=0:=(natDegree_taylor ..).trans hd
  rw[hc,he,add_zero,one_mul] at h₁
  rw[hc,he,add_zero] at h₂
  refine(Nat.add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)).trans ?_
  rw[←mul_assoc b,mul_comm b 2,←add_mul]
  exact Nat.mul_le_mul_right _ hcost
 have hz:=sum_le_sum (s:=univ) (fun i _=>hh i)
 rw[←mul_sum] at hz
 refine hz.trans (Nat.mul_le_mul_left _ ((Scalar7109.Discs.total hi
  (leadingCoeff_ne_zero.mpr hp)).trans ?_))
 have hl:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
 have hs:=(height_le.mp (show height D P≤height D P from le_rfl)) _ hl
 rwa[coeff_natDegree,hd,mul_zero,add_zero] at hs
/-- A rational slope for the supporting line on irreducibles of degree d. -/
def Rate(D d a b w c u v z:ℕ):Prop:=
 0<z∧u*(d+(d-1))≤z*w ∧
 u*(D*d*(d-1))+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  z*(a*x+b*y)≤u*(x*(x-1)+(y-x)^2)+v
instance (D d a b w c u v z:ℕ):Decidable (Rate D d a b w c u v z):=by
 unfold Rate
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem due_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd:0<P.natDegree)(hu:P.natDegree<2130706433)
  (hr:Rate D P.natDegree a b w c u v z)(msg:ι→k):
  dues pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 let d:=P.natDegree
 have ht:=energy_bound K hi hp hd hu D msg
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hp.ne_zero D)
 have hh:(∑i,energy (pin i) (msg i) P)≤D*d*(d-1)+(d+(d-1))*e:=by
  rw[he] at ht
  change _≤D*P.natDegree*(P.natDegree-1)+(P.natDegree+(P.natDegree-1))*e
  rw[mul_add] at ht
  have heq:(P.natDegree+(P.natDegree-1))*(D*P.natDegree)=
    D*(P.natDegree*P.natDegree)+D*P.natDegree*(P.natDegree-1):=by ring
  rw[heq] at ht
  omega
 obtain⟨hz,h₁,h₂,h₃⟩:=hr
 have cell (i:ι):
   z*(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P) ≤
   u*energy (pin i) (msg i) P+v:=by
  have hs:=level_shape hp.ne_zero (pin i) (msg i)
  have hy:=level_cap hp hd (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dues pin msg a b P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (d+(d-1))] at hv
  have hc':=Nat.mul_le_mul_right e h₁
  rw[mul_add,←mul_assoc z w]
  unfold dues d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure AffineData(pin msg:ι→k) (D M:ℕ):Prop where
 test:∀(P:Biv k),P≠0→ P.natDegree=1 →
  ∃f:Polynomial k,f.natDegree≤D∧tr P f≠0 ∧
   M≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ)
variable{M:ℕ}
theorem AffineData.of_two{f g:Polynomial k}(hne:f≠g)
  (hf:f.natDegree≤D)(hg:g.natDegree≤D)
  (hf':M≤(∑i,if f.eval (pin i)=msg i then 1 else 0:ℕ))
  (hg':M≤(∑i,if g.eval (pin i)=msg i then 1 else 0:ℕ)):
  AffineData pin msg D M:=by
 constructor
 intro P hp hd
 by_cases ha:tr P f≠0
 · exact⟨f,hf,ha,hf'⟩
 refine⟨g,hg,?_,hg'⟩
 intro hb
 have he:=(not_not.mp ha).trans hb.symm
 unfold tr at he
 rw[hd,Nat.cast_one,one_mul] at he
 exact hne (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp) (add_left_cancel he))
theorem AffineData.linear(h:AffineData pin msg D M)(hi:Function.Injective pin)
  (hc:Fintype.card ι=262144)(hp:Irreducible P)(hd:P.natDegree=1):
  (∑i,level (pin i) (msg i) 2 P)+M≤height D P+262144:=by
 obtain⟨f,hf,hn,hm⟩:=h.test P hp.ne_zero hd
 have hD:0<P.natDegree:=by omega
 have hdeg:(tr P f).natDegree≤height D P:=by
  have hh:=height_le.mp (show height D P≤height D P from le_rfl)
  have hl:=hh P.natDegree (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp.ne_zero)
  rw[coeff_natDegree,hd,mul_one] at hl
  have hz:(P.coeff 0).natDegree≤height D P:=by
   by_cases h₀:P.coeff 0=0
   · simp[h₀]
   simpa only[mul_zero,add_zero] using hh 0 h₀
  unfold tr
  rw[hd,Nat.cast_one,one_mul,Nat.sub_self]
  exact(natDegree_add_le ..).trans (max_le hz
   ((natDegree_mul_le ..).trans ((Nat.add_le_add_left hf _).trans hl)))
 have hh (i:ι):level (pin i) (msg i) 2 P+(if f.eval (pin i)=msg i then 1 else 0:ℕ) ≤
  rootMultiplicity (pin i) (tr P f)+1:=by
  have hz:=level_cap hp hD (pin i) (msg i)
  by_cases hr:level (pin i) (msg i) 2 P=0
  · rw[hr];split<;>omega
  have he:=max_toll (α:=pin i) (β:=msg i) hD hn (by omega)
  unfold toll at he
  split_ifs at he ⊢<;>omega
 have ht:=sum_le_sum (s:=univ) fun i _=>hh i
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul] at ht
 have hz:=(Scalar7109.Discs.total hi hn).trans hdeg
 omega
structure Profile(D n a b w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b≤w
 rate:∀d,2≤d→d≤n→ ∃u v z,Rate D d a b w c u v z
def LineCap(pin msg:ι→k)(D a b w c:ℕ)(P:Biv k):Prop:=
 ∀Q:Biv k,Q∣P→Irreducible Q→Q.natDegree=1 →
  dues pin msg a b Q+w*D≤w*height D Q+c
theorem AffineData.lineCap(h:AffineData pin msg D M)(hi:Function.Injective pin)
  (hc:Fintype.card ι=262144)(hw:a+b≤w)(hc':(a+b)*(262144-M+D)≤c)
  (P:Biv k):LineCap pin msg D a b w c P:=by
 intro Q _ hQ hD
 have hh (i:ι):a*level (pin i) (msg i) 1 Q+b*level (pin i) (msg i) 2 Q≤
   (a+b)*level (pin i) (msg i) 2 Q:=by
  rw[add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (level_shape hQ.ne_zero _ _).1) _
 have ht:=sum_le_sum (s:=univ) fun i _=>hh i
 rw[←mul_sum] at ht
 have hz:=h.linear hi hc hQ hD
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hQ.ne_zero D)
 rw[hD,mul_one] at he
 have hh':(∑i,level (pin i) (msg i) 2 Q)≤262144-M+D+e:=by omega
 have ha:=Nat.mul_le_mul_left (a+b) hh'
 rw[mul_add] at ha
 have hb:=Nat.mul_le_mul_right e hw
 rw[he,mul_add]
 unfold dues
 omega
include K in
theorem aggregate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:LineCap pin msg D a b w c P):
  dues pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact dues_scalar hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dues pin msg a b G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact dues_scalar hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     exact hl G (dvd_mul_right ..) hG h₁
   obtain⟨u,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact due_rate K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (height_mul hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=dues_mul hG.ne_zero hP pin msg a b
  omega
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{k:Type} [Field k]{H:Form k}{ν:Shape}
 {D d a b n c u v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def LocalLaw(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(ν:Shape)(u:ℕ):Prop:=
 ∀i,μ i≤ν.degree+level (pin i) (msg i) 1 (fiber H ν) ∧
  μ i+(u+2)/3≤ν.degree+level (pin i) (msg i) 2 (fiber H ν)
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem total_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:LineCap pin msg D a b w c (fiber H ν))(hbc:w*D≤c)
  (hr:LocalLaw pin msg μ H ν u):
  (a+b)*(∑i,μ i)+b*((u+2)/3)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 let P:=fiber H ν
 have hs (i:ι):(a+b)*μ i+b*((u+2)/3) ≤
   (a+b)*ν.degree+(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P):=by
  have h₁:=Nat.mul_le_mul_left a (hr i).1
  have h₂:=Nat.mul_le_mul_left b (hr i).2
  rw[mul_add] at h₁
  rw[mul_add,mul_add] at h₂
  rw[add_mul,add_mul]
  unfold P
  omega
 have hj:=sum_le_sum (s:=univ) fun i _=>hs i
 rw[sum_add_distrib,sum_const,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
   smul_eq_mul,←mul_sum,mul_comm 262144,mul_comm 262144] at hj
 have hdeg:=fiber_degree hf
 have hag:=aggregate K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fiber_height hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dues at hag
 unfold P at hj
 omega
variable[CharP k 2130706433]
theorem localLaw_of_precision(hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)
  (hH:Raw.index H=u)(hne:fiber H ν≠0)(hm:∀i,Precision (pin i) (msg i) H (μ i)):
  LocalLaw pin msg μ H ν u:=
 fun i=>Contact.Harvest.no2x hu hν hw hH (fiber_coeff H ν) hne (hm i)
include K in
theorem fit_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hdata:AffineData pin msg D 178295)
  (hwc:(a+b)*(83849+D)≤c)(hbc:w*D≤c)
  (hu:u=6∨u=7)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hm:∀i,Precision (pin i) (msg i) H (μ i)):
  (a+b)*(∑i,μ i)+b*((u+2)/3)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 have hcost:=h.constant
 exact total_rate K hi hc h hf hd (hdata.lineCap hi hc (by omega) hwc _)
  hbc (localLaw_of_precision hu hν hw hH hf hm)
include K in
theorem six_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:Profile D n a b w c)(hdata:AffineData pin msg D 178295)
  (hwc:(a+b)*(83849+D)≤c)(hbc:w*D≤c)
  (hH:Raw.index H=6)(hy:H.degreeOf 3=2)(hd:H.totalDegree≤n+2)
  (hm:∀i,Precision (pin i) (msg i) H (μ i)):
  (a+b)*(∑i,μ i)+b*2*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*2*262144+c*(H.totalDegree-2):=by
 obtain⟨ν,hν,hw,hd',hf⟩:=quadratic_six hH hy
 have hh:=fit_rate K hi hc h hdata hwc hbc (Or.inl rfl) hν hw hH hf (by omega) hm
 rwa[hd'] at hh
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Contact.Harvest
open Finset
def tableFive:ℕ→ℕ→ℕ→Tri→ℕ→ℤ
 | 5,0,2,(0,1,1),t=>if t=0 then 20 else if t=1 then 20 else if t=8 then 8 else if t=2 then 8 else if t=9 then 4 else 0
 | 5,0,2,(1,2,0),t=>if t=0 then 20 else if t=1 then 12 else if t=2 then 4 else 0
 | 5,0,2,(2,0,1),t=>if t=0 then 20 else if t=1 then 4 else if t=8 then 4 else 0
 | 5,0,2,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,2,(5,0,0),t=>if t=0 then 4 else 0
 | 5,1,2,(0,1,1),t=>if t=0 then -40 else if t=1 then -16 else if t=8 then -16 else if t=2 then -4 else if t=32 then -16 else if t=9 then -4 else if t=16 then -4 else if t=33 then -4 else 0
 | 5,1,2,(1,2,0),t=>if t=0 then -80 else if t=1 then -40 else if t=8 then -28 else if t=2 then -16 else if t=32 then -28 else if t=9 then -8 else if t=3 then -4 else if t=33 then -8 else 0
 | 5,1,2,(2,0,1),t=>if t=0 then -40 else if t=1 then -16 else if t=8 then -16 else if t=2 then -4 else if t=32 then -12 else if t=9 then -4 else if t=16 then -4 else 0
 | 5,1,2,(3,1,0),t=>if t=0 then -80 else if t=1 then -32 else if t=8 then -24 else if t=2 then -8 else if t=32 then -24 else if t=9 then -4 else if t=33 then -4 else 0
 | 5,1,2,(5,0,0),t=>if t=0 then -16 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 5,5,2,(0,1,1),t=>if t=40 then 4 else 0
 | 5,5,2,(1,2,0),t=>if t=17 then -4 else 0
 | 5,5,2,(2,0,1),t=>if t=34 then -4 else 0
 | 5,5,2,(3,1,0),t=>if t=11 then 4 else 0
 | 5,5,2,(5,0,0),t=>if t=5 then -4 else 0
 | 5,0,3,(1,2,0),t=>if t=0 then 20 else if t=1 then 12 else if t=2 then 4 else 0
 | 5,0,3,(2,0,1),t=>if t=0 then 20 else if t=1 then 4 else if t=8 then 4 else 0
 | 5,0,3,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,3,(5,0,0),t=>if t=0 then 4 else 0
 | 5,2,3,(1,2,0),t=>if t=0 then 20 else if t=1 then 8 else if t=8 then 12 else if t=32 then 12 else if t=9 then 4 else if t=3 then -4 else if t=16 then 8 else if t=33 then 4 else if t=4 then -4 else 0
 | 5,2,3,(2,0,1),t=>if t=0 then 20 else if t=1 then 16 else if t=8 then 12 else if t=2 then 12 else if t=32 then 12 else if t=9 then 8 else if t=3 then 8 else if t=16 then 4 else if t=33 then 8 else if t=10 then 4 else if t=4 then 4 else 0
 | 5,2,3,(3,1,0),t=>if t=0 then 60 else if t=1 then 32 else if t=8 then 32 else if t=2 then 12 else if t=32 then 32 else if t=9 then 12 else if t=16 then 12 else if t=33 then 12 else if t=4 then -4 else 0
 | 5,2,3,(5,0,0),t=>if t=0 then 24 else if t=1 then 12 else if t=8 then 12 else if t=2 then 4 else if t=32 then 12 else if t=9 then 4 else if t=16 then 4 else if t=33 then 4 else 0
 | 5,0,4,(3,1,0),t=>if t=0 then 20 else if t=1 then 4 else 0
 | 5,0,4,(5,0,0),t=>if t=0 then 4 else 0
 | 5,1,4,(3,1,0),t=>if t=0 then -80 else if t=1 then -32 else if t=8 then -24 else if t=2 then -8 else if t=32 then -20 else if t=9 then -4 else 0
 | 5,1,4,(5,0,0),t=>if t=0 then -16 else if t=1 then -4 else if t=8 then -4 else if t=32 then -4 else 0
 | 5,3,4,(3,1,0),t=>if t=0 then -20 else if t=1 then -16 else if t=8 then -16 else if t=2 then -12 else if t=32 then -16 else if t=9 then -12 else if t=3 then -8 else if t=16 then -12 else if t=33 then -12 else if t=10 then -8 else if t=4 then -4 else 0
 | 5,3,4,(5,0,0),t=>if t=0 then -16 else if t=1 then -12 else if t=8 then -12 else if t=2 then -8 else if t=32 then -12 else if t=9 then -8 else if t=3 then -4 else if t=16 then -8 else if t=33 then -8 else if t=10 then -4 else 0
 | _,_,_,_,_=>0
def fiveRules(u k n loss:ℕ):Bool:=
 tripleList.all fun v=>if wt v=u∧n≤size v then
  tripleList.all fun x=>if wt x≤u∧u≤wt x+k∧(wt x=u→n≤size x) then
   decide (moment x (restrict (u-loss) (tableFive u k n v))=(if x=v then 4 else 0))
   else true
  else true
theorem nek7:fiveRules 5 0 2 2=true :=Kq
theorem nel0:fiveRules 5 1 2 1=true :=Kq
theorem nel4:fiveRules 5 5 2 0=true :=Kq
theorem nek8:fiveRules 5 0 3 3=true :=Kq
theorem nel2:fiveRules 5 2 3 1=true :=Kq
theorem nek9:fiveRules 5 0 4 4=true :=Kq
theorem nel1:fiveRules 5 1 4 2=true :=Kq
theorem nel3:fiveRules 5 3 4 1=true :=Kq
theorem recover_five{u k n r:ℕ}(hu:u=5)
  {v:Tri}(hv:wt v=u)(hn:n≤size v)(hr:fiveRules u k n r=true):
  ∃f:Tri→ℤ,(∀x,u-r<wt x→f x=0) ∧
   (∀x,wt x≤u→u≤wt x+k→(wt x=u→n≤size x) →
    moment x f=if x=v then 4 else 0):=by
 refine⟨restrict (u-r) (tableFive u k n v),fun _ he=>if_neg (not_le.mpr he),?_⟩
 intro x hx hk hm
 have h₀:=List.all_eq_true.mp hr v (in_list (by omega))
 simp only[if_pos (And.intro hv hn)] at h₀
 have h₁:=List.all_eq_true.mp h₀ x (in_list (by omega))
 simpa only[if_pos (And.intro hx (And.intro hk hm)),decide_eq_true_eq] using h₁
end Aster71.Contact.Harvest
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
theorem special_bound5[CharP k 2130706433]{h:Poly}
  {l:ℕ}(hu:u=5)(hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hr:fiveRules u l n r=true)(hr':r≤u)
  (hz:Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)≤l∨u≤l):
  m+r≤ν.degree+Polynomial.rootMultiplicity α
   ((Polynomial.taylor (Polynomial.C β) h).coeff j)+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 have hne:h≠0:=fun ha=>hj (by rw[ha,map_zero,Polynomial.coeff_zero])
 have hn:n≤size (pos ν):=by
  have hq:=Polynomial.leadingCoeff_ne_zero.mpr hne
  rw[←Polynomial.coeff_natDegree,he] at hq
  have hw':ord (ν+Finsupp.single 0 h.natDegree)=u:=by
   rw[←pos_ord,head_pos,h₀]
  simpa only[head_pos] using hmin _ (MvPolynomial.mem_support_iff.mpr hq) hw'
 obtain⟨f,hf,hf'⟩:=recover_five hu h₀ hn hr
 have h₁:=probe_plus_diff (b:=z) hν h₀ he' hg hG (fun x he hk=>hf' x he (by unfold z at hk;omega)) hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-r)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit4 (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+r≤ν.degree+z+j
 omega
end Aster71.Contact.Harvest
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n r:ℕ}
open Scalar7109.Discs Disc18.Triad18
def dcut(n:ℕ):=if n≤3 then 2 else 3
theorem five_single[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m≤ν.degree+z+j∧m+dcut n≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have liftRow {p l r:ℕ} (ht:fiveRules 5 l p r=true) (hp:p≤n) (hr:r≤5)
   (hx:z≤l∨5≤l):m+r≤ν.degree+z+j:=
  special_bound5 rfl hν hw hH he hm hj (fun x h h'=>hp.trans (hmin x h h')) ht hr hx
 change m≤ν.degree+z+j∧m+dcut n≤ν.degree+2*z+j∧2*m+n≤2*(ν.degree+j)+3*z
 have hb:=liftRow nel4 hn Dp (by omega)
 have hd:dcut n=2∨(dcut n=3∧n=4):=by unfold dcut;split<;>omega
 by_cases hz:z=0
 · by_cases h4:n=4
   · have h:=liftRow nek9 (by omega) Dp (by omega)
     omega
   by_cases h3:n=3
   · have h:=liftRow nek8 (by omega) Dp (by omega)
     omega
   have h:=liftRow nek7 hn Dp (by omega)
   omega
 by_cases h4:n=4
 · by_cases h1:z=1
   · have h:=liftRow nel1 (by omega) Dp (by omega)
     omega
   by_cases hz:z≤3
   · have h:=liftRow nel3 (by omega) Dp (by omega)
     omega
   omega
 by_cases h3:n=3∧z≤2
 · have h:=liftRow nel2 (by omega) Dp (by omega)
   omega
 by_cases h1:z=1
 · have h:=liftRow nel0 hn Dp (by omega)
   omega
 omega
theorem five_local[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=5)(hH:Raw.index H=5)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hm:Precision α β H m)
  (hn:2≤n)(hn':n≤4)
  (hmin:∀x∈H.support,ord x=5→n≤size (pos x)):
  m≤ν.degree+level α β 1 h∧m+dcut n≤ν.degree+level α β 2 h ∧
  2*m+n≤2*ν.degree+mid α β h:=by
 refine⟨?_,?_,?_⟩
 · obtain⟨j,hj,h⟩:=attained hne α β 1
   rw[h,one_mul,←add_assoc]
   exact(five_single hν hw hH he hm hj hn hn' hmin).1
 · obtain⟨j,hj,h⟩:=attained hne α β 2
   rw[h,←add_assoc ν.degree]
   exact(five_single hν hw hH he hm hj hn hn' hmin).2.1
 obtain⟨j,hj,hh⟩:=mid_attain hne α β
 rw[hh]
 have hz:=(five_single hν hw hH he hm hj hn hn' hmin).2.2
 omega
end Aster71.Contact.Harvest
end
end
end
