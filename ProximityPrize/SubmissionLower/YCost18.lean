import ProximityPrize.SubmissionLower.Coupon18
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000
section
-- SlopeCharge
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Φ:Type} [Field Φ][Algebra E Φ]{φ:MvPolynomial Coord E →ₐ[E] Φ}
 {U V:Polynomial Φ}{y₀:Coord→E}{ζ:Φ}
def f0B(m e v j:ℕ):=m+v*(j-9)-e*j
theorem uEv{L:ℕ}(hs:(∑i∈J,μ i)+δ=L+γ)
  (hr:(∑i∈J,(min (μ i) 9-3))+4*d≤L)
  (hc:J.card=178276)(hd:d+γ=178276)(h₀:131071≤d):
  36449≤(∑i∈J,(μ i-9))+δ:=by
 have hsum:(∑i∈J,μ i)≤(∑i∈J,(μ i-9))+(∑i∈J,(min (μ i) 9-3))+∑_i∈J,(3:ℕ):=by
  rw[←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by omega)
 rw[sum_const,hc,smul_eq_mul] at hsum
 omega
theorem nYg{L:ℕ}(hs:(∑i∈J,μ i)+δ=L+γ)
  (hr:36449≤(∑i∈J,(μ i-9))+δ)
  (hb:b+e*(L+γ)=m*J.card+h*a+v*36449)
  (hv:v≤e):
  b+(e-v)*δ≤h*a+∑i∈J,f0B m e v (μ i):=by
 have hsum:(∑_i∈J,m)+(∑i∈J,v*(μ i-9)) ≤
   (∑i∈J,f0B m e v (μ i))+∑i∈J,e*μ i:=by
  rw[←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum (fun i _=>by unfold f0B;omega)
 rw[sum_const,smul_eq_mul,mul_comm J.card,←mul_sum,←mul_sum] at hsum
 have hh:=Nat.mul_le_mul_left v hr
 rw[mul_add] at hh
 rw[←hs,mul_add] at hb
 rw[Nat.sub_mul]
 have:=Nat.mul_le_mul_right δ hv
 omega
theorem uEu{y q₀ r₀:ℕ}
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
theorem uEt(hl:Lift P Z₀ (akH pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈axa (aKo pin msg (fun i=>σ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+(e-v)*δ≤D.natDegree*a+∑j∈J,σ j)
  (hx:x.degree≤n)(h₁:g*x.degree+D.natDegree*i≤r)(h₂:ε*x.degree≤e-v):
  (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x=0:=by
 by_contra he
 have ht:=aMq hl.depth hx
  (hl.aLP ctx.degree ctx.aL8 (by rw[akI,ctx.count])) hp.2 z i he
 have hg:=aLQ hp.1 z i
 have hv:=aL4 hl.depth hx hc hr (aLE hz _ _ _ _) hp.1 i
 have hu (j) (hj:j∈J):aGn (pin j)^(σ j) ∣
   (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact aMp hl.depth hx
   (aLD (ctx.akt j hj) (ctx.zero j hj) (aLV hj) A Q) hG
 exact uEu hb (aMt hd ctx.inj hs he hu hv) ht h₁ h₂
theorem uEw(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈axa (aKo pin msg (fun i=>σ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+(e-v)*δ≤D.natDegree*a+∑j∈J,σ j)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e-v):
  ajV φ.toRingHom (point E P) (j+1) (toE (aHC z i T)):=by
 obtain⟨A,Q,hl⟩:=ctx.lift hh he j
 refine hl.aM0 hz ctx.regular hφ (aLF.mpr fun x hx=> ?_)
 have hu:=Nat.le_of_lt_succ hx
 exact ctx.uEt hl hd hz' hs hc hr hp hb hu
  ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
  ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem uEx(hz:Z₀≠0)(hφ:φ (toE H)=0)
  (hh:Raw.index H≤8)(he:ε=1∧Raw.index H≤5∨ε=2)
  (hd:D≠0)(hz':D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hb:b+(e-v)*δ≤D.natDegree*a+∑j∈J,σ j)
  (h₁:g*j+D.natDegree*i≤r)(h₂:ε*j≤e-v):
  ajy φ pin msg (fun i=>σ i) H D (S.swap l) l a w d b r ≤
   afM φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨T,hT,rfl⟩
 rw[SetLike.mem_coe,aNu,aMX,aMU]
 exact ctx.uEw hz hφ hh he hd hz' hs hc hr hT hb h₁ h₂
end Hit
end aaa.aeV
end
end
section
-- TiltReserve
noncomputable section
namespace aaa.adH
variable{ξ χ:ℕ}
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
def Balance[Fintype ι](L:ℕ)(μ:ι→ℕ):=
 ∀M,M*178276≤(∑i,(M-μ i))+L
theorem cfy[CharP k 2130706433][Fintype ι](hi:Function.Injective pin)
  {P:Polynomial k}(hp:P.natDegree≤d){J:Finset ι}
  (hs:∀i∈J,P.eval (pin i)=msg i)(hc:J.card=178276)
  (hμ:∀i,ajj (pin i) (msg i) H (μ i))
  (hn:eval (state P) H≠0):Balance (altitude d H) μ:=by
 have hr:=(aLh (J:=J) (μ:=μ) hi hn
  (fun i h=>aK1 (hs i h) (hμ i).divides)).trans (aKZ hp H)
 intro M
 have h:=aLp J μ 1 M
 rw[hc,one_mul] at h
 simp only[one_mul] at h
 exact h.trans (Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)) hr)
def f0m(m e ξ j:ℕ):=aeV.f0B (m-ξ) e (5*ξ) j
theorem hPq(ht:5*ξ≤e)(m j:ℕ):f0m m e ξ j≤ m:=by
 unfold f0m aeV.f0B
 have:=Nat.mul_le_mul ht (Nat.sub_le j 9)
 omega
def aNg(χ b M:ℕ):=
 if 2≤M∧M≤7 then
  if χ=5∧M=7 then 1441783 else (M-1)*178276+2*131071
 else if M=8 then
  if χ=2 then 1572854
  else if χ=3 then 1463217
  else if b≤10 then 1441783 else 0
 else if M=9 then
  if χ=3∨χ=5 then 1678100
  else if χ=0 then 1594288 else 0
 else 0
def uFn(χ b M L₁ g h:ℕ):=
 let d:=131071+h
 max (if b=11∧χ%10=0∧L₁=12∧M=9 then 618812+8*d else 0) (max (if b=11∧χ%10=0∧L₁=11∧M=9 then 6*178276+83868+4*d else 0) (max (if χ=18∧M=9 then 1416006+2*d else 0)
  (max (if χ=17∧M=9 then min (262144+178276+9*d) (178276+11*d) else 0)
  (max (if χ=17∧M=10 then 524286+10*d else 0)
  (max (if b=8∧M=8 then 6*178276+3*d else 0) (max (if b=9∧χ=26∧M=8 then 6*178276+3*d else 0)
  (max (if b=9∧χ=27∧M=7 then 262144+9*d else 0)
  (max (if b=10∧χ=26∧M=10 then 524288+10*d else 0)
  (max (if b=10∧χ=26∧M=8 then 524286+8*d else 0)
  (max (if b=10∧χ=27∧M=9 then 524288+9*d else 0)
  (max (if b=10∧χ=28∧M=8 then 262144+10*d else 0)
  (max (if b=10∧χ=28∧M=9 then 3*178276+83868+8*d else 0)
  (max (if b=10∧χ=29∧M=10 then 524288+10*d else 0)
  (max (if b=10∧χ=29∧M=9 then 3*178276+83868+8*d else 0)
  (max (if b=10∧χ=29∧M=8 then 6*178276+3*d else 0)
  (max (if b=12∧g=3∧χ=14∧M=10 then 524286+10*d else 0)
  (max (if b=12∧g=3∧χ=16∧M=9 then 524286+9*d else 0)
  (max (if χ<20 then M*178276 else 0)
  (max (if 2≤M∧M≤7 then (M-1)*178276+2*d else 0)
  (max (if M=8∧b≤10 then 262144+9*d else 0)
  (max (if 4≤g∧b-3≤M∧b≤13 then 262144+(b-1)*d else 0)
  (max (if M=9∧b=12∧(3≤g∨χ=25) then min (262144+178276+9*d) (178276+11*d) else 0)
  (max (if M=8∧χ%10=1 then 262144+10*d else 0)
  (max (if M=9∧χ%10=3 then 2*262144+5*178276+2*d else 0)
  (max (if M=9∧χ%10=0 then 6*178276+4*d else 0)
  (max (if 5≤g∧b-4≤M then 262144+(b-1)*d else 0)
  (max (if 6≤g∧b-5≤M then 262144+b*d else 0)
  (max (if 5≤g∧b-2≤M∧b≤12 then 262144+b*d else 0)
  (if g=6∧b-1≤M∧b≤11 then 2*262144+b*d else 0)))))))))))))))))))))))))))))
def hLp(χ b M g:ℕ):=
 let u:=if χ≤31 then 6 else 7
 max (if u=6∧b≤11 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0) (max (if χ%2=1 then M*178276 else 0)
  (max (if u≤g+1∧b<M+g then 262144+(b+g-u)*131071 else 0)
   (if u=6∧4≤g∧b≤13∧b≤M+3 then 262144+(b-1)*131071 else 0)))
def jYf(χ b M L₁ x y h:ℕ):=
 if χ<10 then aNg χ b M else if 30≤χ then hLp χ b M (if x<y then L₁-b else 0) else uFn χ b M L₁ (if x<y then L₁-b else 0) h
theorem uFx(χ b M L₁ x y h:ℕ):
  jYf χ b M L₁ x y 0≤jYf χ b M L₁ x y h:=by
 unfold jYf
 split
 · exact le_rfl
 split
 · exact le_rfl
 generalize (if x<y then L₁-b else 0)=g
 unfold uFn
 dsimp only
 repeat' apply max_le_max
 all_goals split<;>first | exact le_rfl | gcongr<;>omega
def uFy(χ M:ℕ):ℕ:=
 let u:=χ/100
 (if M=8 then u else if M=9 then u/100000000 else if M=10 then u/10000000000000000
  else if M=11 then u/1000000000000000000000000 else 0)%100000000
def amv(χ b M L₁ x y h:ℕ):=
 if χ<100 then jYf χ b M L₁ x y h
 else max (jYf (χ%100) b M L₁ x y h) (uFy χ M/16+(uFy χ M%16)*h)
theorem uFk(χ b M L₁ x y h:ℕ):
  amv χ b M L₁ x y 0≤amv χ b M L₁ x y h:=by
 unfold amv
 split
 · exact uFx ..
 exact max_le_max (uFx ..) (by rw[Nat.mul_zero];omega)
def jYe[Fintype ι](χ b _u L _h L₁ x y:ℕ)(μ:ι→ℕ):=
 (∀M,amv χ b M L₁ x y _h≤(∑i,(M-μ i))+L) ∧
 (χ=31→ b=11→3145704≤(∑i,(9-μ i))+(∑i,(8-μ i))+L+L)
/-- Single-order tickets keep order eight for their second estimate.
For two orders, write the auxiliary order followed by two digits for the main order. -/
def uFr(M:ℕ):=M%100
def uFi(M:ℕ):=if M<100 then 8 else M/100%100
/-- The next two digits store a third order. The higher digits store its weight.
This weight vanishes for single and double tickets. -/
def uFo(M:ℕ):=M/10000%100
def uFp(M:ℕ):=M/1000000
def cfM(χ b u L h L₁ x y M v V r:ℕ):=
 ∀{ι:Type} [Fintype ι] {μ:ι→ℕ},jYe χ b u L h L₁ x y μ →
  262144*r≤v*(∑i,(uFr M-μ i))+V*(∑i,(uFi M-μ i))+uFp M*(∑i,(uFo M-μ i))
structure hPh(χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 aOt:L₁≤L₀
 aKP:∃M v V r,cfM χ b u L h L₁ (L₀-L₁) (a-b+(w-u)) M v V r ∧
  ∀j≤b+u, ∃U Z₀ P T R,L₀≤U∧z≤Z₀∧q₀≤P∧t₀≤T∧r₀≤R∧T≤Z₀∧R≤P ∧
   (∃n,m≤n∧aag.biy (a-b) (w-u) (Z₀-T) (P-R) n) ∧
   aav a w Z₀ P U (f0m m e ξ j)+v*(uFr M-j)+V*(uFi M-j)+uFp M*(uFo M-j)≤δ+r +
    aav (a-b) (w-u) (Z₀-T) (P-R) (U-L₁) (f0m m e ξ j-j)
variable[Fintype ι]{δ L Ht:ℕ}
theorem hPr[CharP k 2130706433](h:hPh χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
  (bal:jYe χ H.totalDegree (Raw.index H) L Ht L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (bmL pin msg (fun i=>f0m m e ξ (μ i)) H a w z q₀ L₀ d n):=by
 obtain⟨M,v,V,r,cap,fee⟩:=h.aKP
 choose U Z₀ P A B hu hz hp₀ htq hr htz hrp hhigh hfee using fun i=>fee (μ i) (aHV hH (hp i).divides)
 let f (i:ι):=bmI H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (Z₀ i-A i) (P i-B i) (U i-L₁) (f0m m e ξ (μ i))
 let T (i:ι):=Image (pin i) (f0m m e ξ (μ i)) ⧸ bmO H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (Z₀ i-A i) (P i-B i) (U i-L₁) (f0m m e ξ (μ i))
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=atj k a w z q₀ L₀ d n)
  (W:=bmL pin msg (fun i=>f0m m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine bmH.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=bmK.mp (hh i)
   exact⟨G,hg⟩)
 rw[bln] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((atj k a w z q₀ L₀ d n).map (f i)) +
   (v*(uFr M-μ i)+V*(uFi M-μ i)+uFp M*(uFo M-μ i))≤δ+r:=by
  have hv:=hPq h.limit m (μ i)
  obtain⟨u,hcap,hb⟩:=hhigh i
  have hcut:atj k a w z q₀ L₀ d n≤frame k a w (Z₀ i) (P i) (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=bgr.mp (bgv hF)
   exact bgr.mpr ⟨h₁,h₂,h₃.trans (hz i),h₄.trans (hp₀ i),h₅.trans (hu i)⟩
  have hwide:H∈frame k H.totalDegree (Raw.index H) (A i) (B i) L₁:=by
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=bgr.mp hh
   exact bgr.mpr ⟨h₁,h₂,h₃.trans (htq i),h₄.trans (hr i),h₅⟩
  have hh':=bmJ (H:=H) hwide
   h.size h.width (htz i) (hrp i) (h.aOt.trans (hu i)) (hp i) hb (show f0m m e ξ (μ i)-μ i≤u by omega)
   (atj k a w z q₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 have bound:=cap bal
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)
end aaa.adH
end
end
section
-- CrestScale
section CrestScale
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def uniform(α:k):ahI k →ₐ[Polynomial k] ahI k:=
 aeval fun i:Coord=>aGg α^2*xx i
def crown(α β:k):ahI k →ₐ[Polynomial k] ahI k:=
 aeval ![aGg α*cc (Polynomial.C β)+xx 0+aGg α*xx 1 +
  aGg α^2*xx 2+aGg α^3*xx 3,xx 0,-2*xx 1,6*xx 2]
theorem bgK(α:k)(i:Coord):uniform α (xx i)=aGg α^2*xx i:=aeval_X _ _
theorem bgA(α β:k)(i:Coord):
  crown α β (xx i)= ![aGg α*cc (Polynomial.C β)+xx 0+aGg α*xx 1 +
   aGg α^2*xx 2+aGg α^3*xx 3,xx 0,-2*xx 1,6*xx 2] i:=aeval_X _ _
theorem bgM(α β:k)(i:Coord):
  uniform α (crown α β (xx i))=aGg α^slope i*aHn α β (xx i):=by
 rw[bgA,aHp]
 fin_cases i<;>simp[bgK,aGe,slope,aGg,algHom_C,map_ofNat]<;>ring
theorem bgN(α:k)(x:Shape)(P:Polynomial k):
  uniform α (monomial x P)=monomial x (aGn α^(2*x.degree)*P):=by
 have he: ∑i:Coord,2*x i=2*x.degree:=by rw[adW];simp[Fin.sum_univ_succ];ring
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (uniform α),bgK,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he,aGg,map_pow]
 ring
theorem bgL(α:k)(F:ahI k)(x:Shape):
  (uniform α F).coeff x=aGn α^(2*x.degree)*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [bgN,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
theorem bgJ(α β:k)(x:Shape)(P:Polynomial k):
  uniform α (crown α β (monomial x P)) =
   aGg α^Finsupp.weight slope x*aHn α β (monomial x P):=by
 have he: ∑i:Coord,slope i*x i=Finsupp.weight slope x:=by
  rw[aei,adW];simp[Fin.sum_univ_succ,slope];ring
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp only[map_mul,map_prod,map_pow,bgM,algHom_C,AlgHom.commutes,mul_pow,←pow_mul]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,he]
 ring
def bgD(α:k)(H:ahI k):ahI k:=
 ∑x∈H.support,aGg α^(aTw H-Finsupp.weight slope x)*monomial x (H.coeff x)
theorem bgF(α β:k)(H:ahI k):
  uniform α (crown α β (bgD α H))=aGg α^aTw H*aHn α β H:=by
 conv=>rhs;arg 2;rw[H.as_sum]
 rw[map_sum,mul_sum,bgD,map_sum,map_sum]
 refine sum_congr rfl fun x hx=> ?_
 have ht:Finsupp.weight slope x≤aTw H:=
  Finset.le_sup (f:=fun x:Shape=>Finsupp.weight slope x) hx
 rw[map_mul,map_mul,bgJ,←mul_assoc,map_pow,map_pow,aGg,algHom_C,algebraMap_eq,
  algHom_C,algebraMap_eq,←pow_add,Nat.sub_add_cancel ht]
theorem bgE(h:aGg α^m∣aHn α β H)(hy:2*y.degree<aTw H+m):
  aGn α∣(crown α β (bgD α H)).coeff y:=by
 have hp:aGg α^(aTw H+m)∣uniform α (crown α β (bgD α H)):=by
  rw[bgF,pow_add];exact mul_dvd_mul (dvd_refl _) h
 have ht:=aIm.mp hp y
 rw[bgL] at ht
 have hd:=(pow_dvd_pow (aGn α) hy).trans ht
 rw[pow_succ] at hd
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α))).mp hd
end aaa.adH
end
end CrestScale
section CrestRoot
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def collapsed(x:Shape):Shape:=
 Finsupp.single 0 (x 0+x 1)+Finsupp.single 1 (x 2)+Finsupp.single 2 (x 3)
theorem bgH(hs:Finsupp.weight slope x=Finsupp.weight slope y)
  (he:collapsed x=collapsed y):x=y:=by
 have a:=DFunLike.congr_fun he 0
 have b:=DFunLike.congr_fun he 1
 have c:=DFunLike.congr_fun he 2
 simp[collapsed] at a b c
 rw[aei,aei,adW,adW] at hs
 ext i
 fin_cases i<;>simp<;>omega
theorem bgy(x:Shape):(collapsed x).degree=x.degree:=by
 rw[adW,adW]
 simp[collapsed]
local notation "Ck" => MvPolynomial.C (σ:=Coord) (R:=k)
local notation "Xk" => MvPolynomial.X (R:=k) (σ:=Coord)
theorem bgB(α β:k)(x:Shape)(p:Polynomial k):
  MvPolynomial.map (Polynomial.evalRingHom α) (crown α β (monomial x p)) =
  monomial (collapsed x) (p.eval α*(-2:k)^(x 2)*6^(x 3)):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 have h₀:crown α β (xx 0)=aGg α*cc (Polynomial.C β)+xx 0+aGg α*xx 1 +
   aGg α^2*xx 2+aGg α^3*xx 3:=bgA α β 0
 have h₁:crown α β (xx 1)=xx 0:=bgA α β 1
 have h₂:crown α β (xx 2)= -2*xx 1:=bgA α β 2
 have h₃:crown α β (xx 3)= 6*xx 2:=bgA α β 3
 have h₄:(∏n:Coord,xx n^x n)=xx 0^x 0*xx 1^x 1*xx 2^x 2*xx 3^x 3:=by
  simp[Fin.prod_univ_succ,mul_assoc]
 rw[h₄]
 simp only[map_mul,map_pow,h₀,h₁,h₂,h₃,algHom_C,algebraMap_eq]
 simp[aGg,aGn,map_ofNat,mul_pow]
 rw[←neg_mul,mul_pow,show(-2: MvPolynomial Coord k)=Ck (-2) by rw[map_neg,map_ofNat],
  show(6: MvPolynomial Coord k)=Ck 6 by rw[map_ofNat]]
 simp only[←map_pow,MvPolynomial.X_pow_eq_monomial,C_mul_monomial,monomial_mul_monomial,
  one_mul,mul_one,collapsed,Finsupp.single_add,add_assoc,mul_assoc]
theorem bgC(hx:x∈H.support)(ht:Finsupp.weight slope x=aTw H)
  (α β:k):
  (MvPolynomial.map (Polynomial.evalRingHom α) (crown α β (bgD α H))).coeff (collapsed x)=
   (H.coeff x).eval α*(-2:k)^(x 2)*6^(x 3):=by
 let ρ:=MvPolynomial.map (σ:=Coord) (Polynomial.evalRingHom α)
 have hl:ρ (aGg α)=0:=by simp[ρ,aGg,aGn]
 change (ρ _).coeff _=_
 rw[bgD,map_sum,map_sum,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem x hx]
 · rw[ht,Nat.sub_self,pow_zero,one_mul]
   exact(congrArg (fun f:MvPolynomial Coord k=>f.coeff (collapsed x))
    (bgB α β x (H.coeff x))).trans ((coeff_monomial _ _ _).trans (ite_eq_left rfl))
 intro y hy hn
 have hs:Finsupp.weight slope y≤aTw H:=
  Finset.le_sup (f:=fun x:Shape=>Finsupp.weight slope x) hy
 rcases lt_or_eq_of_le hs with hv|hv
 · have h₀:ρ (crown α β (aGg α))=0:=by rw[aGg,algHom_C,algebraMap_eq];exact hl
   rw[map_mul,map_mul,map_pow,map_pow,h₀,zero_pow (Nat.sub_pos_of_lt hv).ne',zero_mul];simp
 rw[hv,Nat.sub_self,pow_zero,one_mul]
 have h₁:collapsed y≠collapsed x:=fun h=>hn (bgH (hv.trans ht.symm) h)
 unfold ρ
 rw[bgB,coeff_monomial]
 split<;>first | contradiction | rfl
theorem bgG[CharP k 2130706433](h:aGg α^m∣aHn α β H)
  (hx:x∈H.support)(ht:Finsupp.weight slope x=aTw H)(hv:x 0< m):
  aGn α∣H.coeff x:=by
 have hp:2*(collapsed x).degree<aTw H+m:=by
  rw[bgy,←ht,aei,adW];omega
 have he:=bgE h hp
 rw[aGn,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def] at he ⊢
 have hh:=bgC hx ht α β
 rw[MvPolynomial.coeff_map,Polynomial.coe_evalRingHom,he] at hh
 have hu:(2:k)≠0:=by
  rw[←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 2).mp (by decide)
 have hw:(6:k)≠0:=by
  rw[←Nat.cast_ofNat];exact mt (CharP.cast_eq_zero_iff k 2130706433 6).mp (by decide)
 exact(mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hw))).resolve_right
  (pow_ne_zero _ (neg_ne_zero.mpr hu))
end aaa.adH
end
end CrestRoot
section CrestBound
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem bgz(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hx:x∈H.support)(ht:Finsupp.weight slope x=aTw H)(hv:x 0< m)(d:ℕ):
  262144+d*x.degree≤(∑i,(m-μ i))+altitude d H:=by
 let v:=fun i=>if x 0<μ i then 1 else (0:ℕ)
 have hv':262144≤(∑i,(m-μ i)) + ∑i,v i:=by
  have he:262144= ∑_i:ι,(1:ℕ):=by simp[hc]
  rw[←sum_add_distrib,he]
  exact sum_le_sum (fun i _=>by unfold v;split<;>omega)
 have hr:=aLh (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _=>by
  unfold v
  split
  · rw[pow_one];exact bgG (hp i).divides hx ht ‹_›
  rw[pow_zero];exact one_dvd _)
 have hh:=Raw.af6 d H x hx
 omega
end aaa.adH
end
end CrestBound
end
section
namespace aaa.bgQ
open Finset
variable{a w p P R b m k v r t j u δ:ℕ}
theorem nUp(hR:0<R)(hv:m+P+R≤a+v):
  tail a m P R≤tail a m P (R-1)+(R+1)*triangle (v-1):=by
 unfold tail
 rw[sum_range_succ']
 rw[Nat.sub_zero,show R-1+1=R by omega]
 refine Nat.add_le_add (sum_le_sum fun i hi=> ?_) ?_
 · rw[show R-(i+1)=R-1-i by omega]
 unfold kaz
 rw[show(R+1)*triangle (v-1)= ∑_∈range (R+1),triangle (v-1) by rw[sum_const,card_range,smul_eq_mul]]
 exact sum_le_sum fun i _=>(dTA _ (by omega:m+P+R-(a+2*i)≤v)).trans (j94 ..)
def au4(w p:ℕ):=2*tri (w/2-p)
theorem nUo(hw:w%2=1)(hp:2*p≤w):
  correction a w p m≤correction a (w-1) p m +
   au4 w p*triangle (bm1 a w p m-1):=by
 rw[correction,correction,au4,kby,triangle,show(w-1)/2=w/2 by omega,
  mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-1-2*(p+1+i)=w-2*(p+1+i)-1 by omega,
   show 2*(w/2-p-i)=w-2*(p+1+i)+1 by omega]
 exact nUp (by omega) (by unfold bm1;omega)
def nQu(a w p m b u r j:ℕ):=
 if u=6 then kbj a w p m b r j else
  kbj a (w-1) p m b r j+au4 w p*tri (bm1 a w p m-1)
theorem nUq(hp:3≤p)(hw:2*(p+1)+1≤w)(hb:b≤a)(hj:j≤m)
  (hu:u=6∨u=7∧w%2=1)(hr:r=2∨r=3):
  correction a w p m≤correction (a-b) (w-u) (p-r) (m-j)+nQu a w p m b u r j:=by
 unfold nQu
 rcases hu with rfl|⟨rfl,ho⟩
 · rw[if_pos rfl]
   exact both hp (by omega) hb hj hr
 rw[if_neg (by decide:¬ (7:ℕ)=6),kby,←Nat.add_assoc,show w-7=w-1-6 by omega]
 exact(nUo ho (by omega)).trans
  (Nat.add_le_add_right (both hp (by omega) hb hj hr) _)
def nRV(a w k m b u t j:ℕ):=
 Trim.fuS (w-3*(k+1)) (w-u-3*(k-t+1)) (Trim.arg w m a k)
  (Trim.arg (w-u) (m-j) (a-b) (k-t))
def biP(a w k p b u t r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧w-u-3*(k-t+1)≤w-3*(k+1)∧3≤p∧2*(p+1)+1≤w ∧
   (u=6∨u=7∧w%2=1)∧(r=2∨r=3) ∧
   value a w k p m+12*(nRV a w k m b u t j+nQu a w p m b u r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-u) (k-t) (p-r) (m-j))
theorem biQ(h:biP a w k p b u t r m δ j=true):
  aav a w k p m≤δ+aav (a-b) (w-u) (k-t) (p-r) (m-j):=by
 simp only[biP,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hu,hr,hg⟩:=h
 have x:=kbi (kbe h₁)
 have y:=kbi (kbe h₂)
 have he:=nUq hp hw hb hj hu hr
 have hf:Trim.fuX (a-b) (w-u) (k-t) (m-j)≤Trim.fuX a w k m+nRV a w k m b u t j:=by
  unfold Trim.fuX nRV
  exact Trim.fuT hk (Nat.sub_le k t)
 omega
end aaa.bgQ
end
section
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
def biN(a w z p:ℕ):Bool:=
 if w≤z then decide (w≤a∧w≤2*p+1)
 else biF a w z && decide (w≤2*p+1∨(2*p≤w∧(3*z≤w∧z+2≤p∧2*w≤5*p+4)∧w≤2*p+z))
theorem biO(hh:biN a w z p=true):Model a w z p:=by
 unfold biN at hh
 split at hh
 next h=>
  rw[decide_eq_true_eq] at hh
  exact .plain hh.1 hh.2 h
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨h,hp|⟨h₁,h₂,h₃⟩⟩:=hh
 · exact .cropped hp (biG h)
 exact .both h₁ h₂ h₃ (biG h)
def biL(a w z p m:ℕ):=
 if w≤z then decide (w≤a∧w≤2*p+1) && hot a w m
 else decide (m≤a+2*w∧(w≤2*p+1∨(2*p≤w∧(3*z≤w∧z+2≤p∧2*w≤5*p+4)∧w≤2*p+z))) &&
  biJ a w z
theorem biM(hh:biL a w z p m=true):
  ∃n,m≤n∧aag.biy a w z p n:=by
 unfold biL at hh
 split at hh
 next hz=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨n,hm,hb⟩:=aTE hh.1.1 hh.2
  exact⟨n,hm,biH hh.1.2 hz hb⟩
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hm,hp⟩,hc⟩:=hh
 have h:=biK hc
 refine⟨_,hm,?_⟩
 rcases hp with hp|⟨h₁,h₂,h₃⟩
 · exact biD hp h
 simp only[biJ,decide_eq_true_eq] at hc
 refine⟨le_rfl,?_⟩
 rw[aag.aas,←bgQ.biB (by omega)]
 exact bgQ.balanced hc.1 le_rfl h₂ h₁ h₃ h.2
def bhb(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 if w≤z then
  decide (w≤a∧w-u≤a-b∧w≤2*p+1∧w-u≤2*(p-r₀)+1∧w-u≤z-t₀ ∧
   aFL a w m≤δ+aFL (a-b) (w-u) (m-j))
 else if w≤2*p+1 then
  decide (w-u≤2*(p-r₀)+1) && Trim.biR t₀ a w z b u m 0 δ j
 else if t₀=2∧u=6 then
  decide (t₀=2∧u=6∧3*z≤w∧3*(z-2)≤w-6) && bgQ.biz a w z p b r₀ m δ j
 else decide (3*z≤w∧3*(z-t₀)≤w-u) && bgQ.biP a w z p b u t₀ r₀ m δ j
theorem bhc(hh:bhb b u a w z p t₀ r₀ m j δ=true):
  aml a w z p m≤δ+aml (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 unfold bhb at hh
 split at hh
 next hz=>
  rw[decide_eq_true_eq] at hh
  obtain⟨ha,ht,hp,hq,hk,he⟩:=hh
  rw[biI hp hz,biI hq hk,aFM ha,aFM ht]
  exact he
 split at hh
 next hp=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨hr,hh⟩:=hh
  rw[biS hp,biS hr]
  simpa only[zero_mul,Nat.sub_zero,zero_add,one_mul] using Trim.biC hh
 split at hh
 · rw[Bool.and_eq_true,decide_eq_true_eq] at hh
   obtain⟨⟨rfl,rfl,hz,hk⟩,hh⟩:=hh
   rw[aml,aml,←bgQ.biB hz,←bgQ.biB hk]
   exact bgQ.biA hh
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hz,hk⟩,hh⟩:=hh
 rw[aml,aml,←bgQ.biB hz,←bgQ.biB hk]
 exact bgQ.biQ hh
end aaa.adH
end
end
section
section BevelCouple
section
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀ Y₁ X₀ X₁:ℕ}
theorem bhg{x y d:ℕ}(h:x≤y+d):
  bgV x≤bgV y+((d+2)/3+1):=by
 unfold bgV
 by_cases h₁:y≤x
 · omega
 omega
def extra(Y₀ X₀ d:ℕ):=
 ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1))*((d+2)/3+1)
/-- Compare the capped tails pointwise on the residual board. Only the entries
stamped by a point in the small triangle can contribute to the error. -/
theorem bhf{a' w' z' m':ℕ}(hc:Y₁≤Y₀)(hz:Y₀≤2*z)
  (h₁:m'+w'+a+4*z≤ m+w+a'+4*z'+d)(h₂:m'+w'+Y₁≤a'+4*z'+X₀):
  bhu a' w' z' Y₁ m'≤bhu a w z Y₀ m+extra Y₀ X₀ d:=by
 let S:=bg7 a' w' z' Y₁ m'
 have hm:S⊆bho Y₀:=(filter_subset ..).trans (bhp hc)
 have ha:bhu a' w' z' Y₁ m'= ∑v∈S,bgV (corner a' w' z' m' v):=by
  refine(sum_subset (filter_subset ..) ?_).symm
  intro v hv hn
  have hn':corner a' w' z' m' v=0:=
   Nat.eq_zero_of_not_pos fun ht=>hn (mem_filter.mpr ⟨hv,ht⟩)
  rw[hn']
  decide
 rw[ha]
 have hd (v:Quad) (hv:v∈S):corner a' w' z' m' v≤corner a w z m v+d:=by
  rcases v with ⟨i,j,t,r⟩
  have:=bhm.mp (hm hv)
  simp only[corner,height]
  omega
 have he:=sum_le_sum (fun v hv=>bhg (hd v hv))
 rw[sum_add_distrib,sum_const,smul_eq_mul] at he
 refine he.trans (Nat.add_le_add (sum_le_sum_of_subset hm) (Nat.mul_le_mul_right _ ?_))
 have ht:=bg8 h₂
 exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
theorem bhe{a' w' z' m' p':ℕ}(hc:Y₁≤Y₀)
  (h:ajh a w z p Y₀ m)(h':ajh a' w' z' p' Y₁ m')
  (h₁:m'+w'+a+4*z≤ m+w+a'+4*z'+d)(h₂:m'+w'+Y₁≤a'+4*z'+X₀)
  (hr:(∑x∈bgQ.ayn a w z p,bgQ.charge w z p m x)+bg9 a' w' Y₁ m' +
     extra Y₀ X₀ d ≤
   (∑x∈bgQ.ayn a' w' z' p',bgQ.charge w' z' p' m' x)+bg9 a w Y₀ m+r):
  aav a w z p (a+w-Y₀) m≤aav a' w' z' p' (a'+w'-Y₁) m'+r:=by
 have ht:=bhf hc h.arP h₁ h₂
 rw[bgU h,bgU h',bht,bht] at hr
 omega
end aaa.adH
end
end
end BevelCouple
section BevelBill
section
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
theorem bha(h:a+w≤L₀)(z p m:ℕ):
  aav a w z p L₀ m=aml a w z p m:=by
 have ht:tiles a w z p L₀=bgQ.ayn a w z p:=by
  ext x
  rw[afH,bgQ.inside,ad8]
  omega
 rw[aav,ht,aml]
 symm
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨ha,hw,_⟩:=bgQ.inside.mp hx
 have hh:=adW x
 rw[ad8] at hw
 by_cases ho:offset L₀ x.degree=0
 · simp only[charge,bgQ.charge,ho,Nat.sub_zero]
 unfold offset at ho
 let t:=offset L₀ x.degree
 let v:=w-(x 1+2*x 2+3*x 3)
 have hv:v≤x 0-t:=by unfold v t offset;omega
 rw[bgQ.charge,charge]
 dsimp only[asd.bg6.fee,asd.bg6.auT]
 rw[bhl (show v≤x 0 by omega),bhl hv]
 generalize asd.bhn v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3))=g
 have ha':t≤x 0:=by unfold t offset;omega
 change m-(x 0+_)=m-t-(x 0-t+_)
 omega
def bhd(a w z p Y₀ m:ℕ):=decide (
  2*w≤a∧2*Y₀≤w∧Y₀≤2*z∧Y₀≤p ∧
  m+Y₀≤a∧m+w+3*Y₀≤a+4*p∧m+w+Y₀≤a+2*(z+p))
theorem bhk(h:bhd a w z p Y₀ m=true):ajh a w z p Y₀ m:=by
 simp only[bhd,decide_eq_true_eq] at h
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=h
 exact⟨⟨by omega,h₂,h₃,h₄⟩,h₅,h₆,h₇⟩
theorem ajh.lower(h:ajh a w z p Y₀ m)(hn:n≤ m):
  ajh a w z p Y₀ n:=by
 have h₁:=h.first
 have h₂:=h.second
 have h₃:=h.last
 exact⟨h.toFit,by omega,by omega,by omega⟩
def bhs(a w z Y₀ m a' w' z' Y₁ m':ℕ):=
 extra Y₀ (m'+w'+Y₁-(a'+4*z')) (m'+w'+a+4*z-(m+w+a'+4*z'))
def bhq(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=bhh (a-b) (w-u) Y₁ (m-j)+bhs a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let aaP:=bhh a w Y₀ m+δ
 decide (out≤aaP) && bhb b u a w z p t₀ r₀ m j (aaP-out)
theorem bhr(hc:Y₁≤Y₀)(h:ajh a w z p Y₀ m)
  (h':ajh (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:bhq b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  aav a w z p (a+w-Y₀) m ≤
  δ+aav (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[bhq,Bool.and_eq_true,decide_eq_true_eq,bhj] at he
 have hb:=bhc he.2
 rw[add_comm δ]
 refine bhe (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold aml at hb
 unfold bhs at he hb
 omega
end aaa.adH
end
end
end BevelBill
end
section
section BevelMeter
section
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
def bkg (b u a w z p L₀ t₀ r₀ L₁ m e δ:ℕ):=
 decide (b≤a∧u≤w∧t₀≤z∧r₀≤p∧L₁≤L₀) &&
 biL (a-b) (w-u) (z-t₀) (p-r₀) m &&
 (if a+w≤L₀ then
   decide (a-b+(w-u)≤L₀-L₁) &&
   aaq.check (fun j=>bhb b u a w z p t₀ r₀ (m-e*j) j δ) (b+u+1)
  else
   let y:=a+w-L₀
   let v:=a-b+(w-u)-(L₀-L₁)
   decide (L₀-L₁≤a-b+(w-u)∧v≤y) &&
   bhd a w z p y m && bhd (a-b) (w-u) (z-t₀) (p-r₀) v m &&
   aaq.check (fun j=>bhq b u a w z p t₀ r₀ y v (m-e*j) j δ) (b+u+1))
theorem bkh (h:bkg b u a w z p L₀ t₀ r₀ L₁ m e δ=true):
  bim b u a w z p L₀ t₀ r₀ L₁ m e δ:=by
 unfold bkg at h
 rw[Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hw,hz,hp,hL⟩,ht⟩,h⟩:=h
 refine⟨ha,hw,hz,hp,hL,biM ht,fun j hj=> ?_⟩
 refine⟨L₀,le_rfl,?_⟩
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 split at h
 next h₀=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at h
  rw[bha h₀,bha h.1]
  have hv:=aaq.checked h.2 (Nat.lt_succ_of_le hj)
  exact bhc hv
 next h₀=>
  simp only[Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨⟨hv,hy⟩,h₁⟩,h₂⟩,h⟩:=h
  have he:=aaq.checked h (Nat.lt_succ_of_le hj)
  have hh:=bhr (δ:=δ) (j:=j) hy ((bhk h₁).lower (Nat.sub_le m (e*j)))
   ((bhk h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e*j))))
   he
  rwa[Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh
/-- Use a separate slope for every contact order when no individual
coordinate or pair cutoff is active. -/
def bkl (b u a w z p L₀ t₀ r₀ L₁ m e δ:ℕ):=
 if L₀<a+w∧z=w∧p=w∧t₀=u∧r₀=u then
  Flat.ajs b u a w (a+w-L₀) L₁ m e δ
 else bkg b u a w z p L₀ t₀ r₀ L₁ m e δ
theorem bkm (h:bkl b u a w z p L₀ t₀ r₀ L₁ m e δ=true):
  bim b u a w z p L₀ t₀ r₀ L₁ m e δ:=by
 unfold bkl at h
 split at h
 next h₀=>
  obtain⟨hl,hz,hp,ht,hr⟩:=h₀
  subst z p t₀ r₀
  simp only[Flat.ajs,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hb,hu,hL⟩,ht⟩,hs⟩:=h
  rw[Nat.sub_sub_self hl.le] at hL
  refine⟨hb,hu,hu,hu,hL,Flat.biM ht,fun j hj=> ?_⟩
  have hh:=Flat.checked hs (Nat.lt_succ_of_le hj)
  simp only[Flat.bkk,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨⟨hz,hx,hy⟩,hc⟩:=hh
  let localY:=Flat.bkf b u a w (a+w-L₀) (m-e*j)
  have hY:localY≤a+w-L₀:=min_le_left ..
  have hZ:b+u≤L₁+localY:=hz
  refine⟨a+w-localY,by omega,?_⟩
  have hq:=Flat.step_sound (Flat.bki hx) (Flat.bki hy) hc
  rw[Nat.succ_mul,←Nat.sub_sub,show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
  exact hq
 next=>exact bkh h
end aaa.adH
end
end
end BevelMeter
section BevelCorner
section
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {K₀:Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI K₀} {x y:Shape} {α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open aap Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
open aab
variable {k i' h' k':ℕ}
def bkb (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 biq l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c<bip l a w z q₀ L₀ t₀ r₀ L₁ b u n L h
theorem bkb.linear (hp:0<p+q)
  (hj:aTy p q i j k) (hh:aTy p q i' h' k')
  (hi:allowed (131071+i') i m e) (hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i') (h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k'):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.aEO ((aTy.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (adH.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (aTy.fixed p q (131071*adH.degree a w z q₀ L₀))).add (hh.right (adH.depth a w z q₀ L₀))).add
  (aTy.fixed p q (262144*δ))).add (aTy.fixed p q c)).scale (l+1)).add
  (hh.right (adH.bjx a w z q₀ L₀))
 have hs:=(((((ht.right (adH.count a w z q₀ L₀)).add (hj.right (adH.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (aTy.fixed p q (131071*adH.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (adH.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (adH.bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
theorem bkb.a5y (hs:allowed 131071 j m e)
  (hi:i=131071*b∨131961*b≤ i) (hj:max i (131961*b)≤j)
  (h₀:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131961*b)) 890)
  (h₂:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃:bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 890)
  (hh:h≤890) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=a5o hs (hh₀.trans hr) hh
 have hy:=a5o hs le_rfl hh
 have hA:=bkb.linear hp (a5t hh hq hi) hq
  (a5o hs (hl.trans hr) (by decide)) hx
  (a5o hs hj le_rfl) h₀ h₁
 have hB:=bkb.linear hp (aTy.fixed p q j) hq
  (a5o hs le_rfl (by decide)) hy
  (a5o hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact bkb.linear hp hr' (aTy.fixed r s h) hx (a5o hs hr hh) hy hA hB
def bkd (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=ajr (131071+h) L m e
 decide ((l+1)*(n*bjC (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*bjE a w z q₀ L₀+h*bjG a w z q₀ L₀+262144*δ+c)
  +h*bjI a w z q₀ L₀ <
  (l+1)*(n*bjC a w z q₀ L₀+L*bjC (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*bjE (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*bjG (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*bjI (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
theorem bke (ha:Model a w z q₀) (ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (hc:bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  bkb b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold bkb
 dsimp only[biq,bip]
 rw[←bjD h₁ ha,←bjD h₂ ht,←bjF h₁ ha,
  ←bjF h₂ ht,←bjH h₁ ha,←bjH h₂ ht,
  ←bjJ h₁ ha,←bjJ h₂ ht]
 exact of_decide_eq_true hc
end aaa.adH
end
end
end BevelCorner
section BevelFund
section
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable {L₀ L₁ t₀ δ localY₀₀ localY₀₁ X₀:ℕ}
open aab
variable {g g₀ g₁:ℕ}
def ready (a w z p L:ℕ):=
 biN a w z p && bhd a w z p (a+w-L) 0
theorem bkj (hh:ready a w z p L=true):
  Model a w z p∧Fit a w z p (a+w-L):=by
 rw[ready,Bool.and_eq_true] at hh
 exact⟨biO hh.1,(bhk hh.2).toFit⟩
structure atH where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
def atH.check (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ) (x:atH):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨131961*b≤ i)∧max i (131961*b)≤j ∧
  e*(j+178276-131071)+j+131071*(a-b)≤m*178276) &&
  bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131961*b)) 890 &&
  bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && bkd b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 890 &&
  bkl b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
def bka (b u a w z q₀ t₀ r₀ l d c g L h:ℕ):=
 ∃L₀ L₁ m e δ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
  allowed (131071+h) L m e∧bgn b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
theorem atH.sound (x:atH) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤890) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  bka b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,localY₀⟩
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=bkj hA
 obtain⟨hN,hG⟩:=bkj hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071 by omega)
  unfold ajr
  omega
 exact⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,a5o ha hr hh,
  bkm hm,hL,hL₀,hL₁,hw,
  bkb.a5y ha hi hj (bke hM hN hF hG h₀)
   (bke hM hN hF hG h₁) (bke hM hN hF hG h₂)
   (bke hM hN hF hG h₃) hh hl hr hd⟩
end aaa.adH
end
end
end BevelFund
section BevelCoverage
section
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
def Coverage (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,h≤890→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  bka b u a w z q₀ t₀ r₀ l d c g L h
def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List atH→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs
theorem agree {xs:List atH}
  (hx:pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L g hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L g hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.sound hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hh hd (by omega) hr hg hk
theorem Coverage.join (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  Coverage b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hh hd hl he hg hk
 exact h₁ h L g hh hd he hr hg hk
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def bkc (b u a w z q₀ t₀ r₀ l d c:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178276+1) 0 u
theorem bhZ (hm:bkc b u a w z q₀ t₀ r₀ l d c)
  (hh:h≤890) (hd:(131071+h)*b≤L) (hr:L≤(b+u)*178276) (H:ahI k)
  (hb:H.totalDegree=b) (hu:Raw.index H=u):
  ∃L₀ L₁ m e δ,aTw H≤L₁∧(aTw H=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
   allowed (131071+h) L m e∧bgn b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:=by
 have⟨hs,ht⟩:=aTr H
 rw[hb] at hs
 rw[hb,hu] at ht
 have hx:=hm h L (aTw H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
 rwa[bka,Nat.add_sub_of_le hs] at hx
end aaa.adH
end
end
end BevelCoverage
end
section
-- TiltCarry
noncomputable section
namespace aaa.adH
variable{ξ χ:ℕ}
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
section
variable[Fintype ι][CharP k 2130706433]
theorem hPl(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:hPh χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:jYe χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:biq l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   bip l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (bnt pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=bnm a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=bns hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=bjf hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=bjf hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=hPr hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=bnv hh hD hM.size hM.width hM.cap hM.joint hM.aOt ht hp pin msg (fun i=>f0m m e ξ (μ i))
  (131071+h) (n+h*a)
 exact aaa.aab.aKV (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (bjx a w z q₀ L₀) (bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure Flexible(χ ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 ajs:hPh χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
 aaR:a≤l
 root:a≤L₀
 adu:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤ajr (131071+h) L m e
 extra:biq l a w z q₀ L₀ t₀ r₀ L₁ b u (ajr (131071+h) L m e) h δ c <
  bip l a w z q₀ L₀ t₀ r₀ L₁ b u (ajr (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem hPo(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=2)(hQ:aeA H=r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:jYe χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 2 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   aag.aaQ a w z q₀ r₀ H.totalDegree (Raw.index H) (aag.afz r₀ (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈aag.afr φ l a w z q₀ r₀ (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤2∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
 have h₁:=hPl hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hr (t:ℕ):=aag.biu hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width)
  ((aag.bhY H).trans hZ) hM.ajs.cap ((aag.bhX H).trans hQ) hM.ajs.joint l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) (Or.inl hQ) hs bgw
  (aag.biw φ l a w z q₀ r₀) (aag.biv φ l a w z q₀ r₀)
  (fun _=>aag.bis) (fun t _=>hr t)
  (fun P hP=>aag.bir φ (afg le_rfl (fun _ h=>(bio.mp (bgv h)).1) (bgw hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end
end aaa.adH
end
end
section
-- TiltRates
section TiltRates
section
noncomputable section
namespace aaa.adH
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable{L₀ L₁ t₀ δ trim₀ trim₁ X₀:ℕ}
variable{M B C J V Z₁ h₀ χ ξ:ℕ}
def uFg(χ b x y L₁ M B V C J Z₁ h₀:ℕ):=
 decide (262144*(C-(890-h₀)*Z₁) ≤
  B*(amv χ b (uFr M) L₁ x y h₀-J)+V*(amv χ b (uFi M) L₁ x y h₀-J)+uFp M*(amv χ b (uFo M) L₁ x y h₀-J))
/-- Discrete convexity between a height and the last two heights. -/
def Chord(h a b c:ℕ):=(890-h)*b≤a+(889-h)*c
theorem Chord.high{h a b c a' b' c':ℕ}(hx:Chord h a b c)
  (hy:Chord h a' b' c'):Chord h (max a a') (max b b') (max c c'):=by
 unfold Chord at *
 rcases le_total b b' with he|he
 · rw[max_eq_right he]
   exact hy.trans (Nat.add_le_add (le_max_right ..) (Nat.mul_le_mul_left _ (le_max_right ..)))
 rw[max_eq_left he]
 exact hx.trans (Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_left _ (le_max_left ..)))
theorem Chord.line{h:ℕ}(x y:ℕ)(hh:h≤889):
  Chord h (x+y*(131071+h)) (x+y*(131071+889)) (x+y*(131071+890)):=by
 unfold Chord
 have h₀:890-h=889-h+1:=by omega
 rw[h₀]
 have h₁:h+(889-h)=889:=by omega
 nlinarith only[congrArg (fun v:ℕ=>v*y) h₁]
theorem Chord.flat{h:ℕ}(x:ℕ)(hh:h≤889):Chord h x x x:=by
 simpa using Chord.line x 0 hh
theorem uFh(χ b M L₁ x y h:ℕ)(hl:1≤h)(hh:h≤889):
  Chord h (jYf χ b M L₁ x y h) (jYf χ b M L₁ x y 889) (jYf χ b M L₁ x y 890):=by
 unfold jYf
 split
 · exact Chord.flat _ hh
 split
 · exact Chord.flat _ hh
 generalize (if x<y then L₁-b else 0)=g
 unfold uFn
 dsimp only
 repeat' apply Chord.high
 all_goals split
 all_goals try first | exact Chord.flat _ hh | exact Chord.line _ _ hh
 all_goals rw[min_eq_left (by omega),min_eq_left (by decide),min_eq_left (by decide)]
 all_goals exact Chord.line _ _ hh
theorem uFj(χ b M L₁ x y h:ℕ)(hl:1≤h)(hh:h≤889):
  Chord h (amv χ b M L₁ x y h) (amv χ b M L₁ x y 889) (amv χ b M L₁ x y 890):=by
 unfold amv
 split
 · exact uFh _ _ _ _ _ _ _ hl hh
 apply Chord.high (uFh _ _ _ _ _ _ _ hl hh)
 have line (p q:ℕ):Chord h (p+q*h) (p+q*889) (p+q*890):=by
  unfold Chord
  have h₀:890-h=889-h+1:=by omega
  rw[h₀]
  have h₁:h+(889-h)=889:=by omega
  nlinarith only[congrArg (fun v:ℕ=>v*q) h₁]
 exact line _ _
theorem Chord.net{h a b c:ℕ}(hx:Chord h a b c)(hh:h≤889)(J:ℕ):
  Chord h (a-J) (b-J) (c-J):=by
 unfold Chord at *
 rw[Nat.mul_sub]
 apply Nat.sub_le_iff_le_add.mpr
 apply hx.trans
 rw[show 890-h=889-h+1 by omega,add_mul,one_mul]
 have hy:(889-h)*c≤(889-h)*((c-J)+J):=Nat.mul_le_mul_left _ (by omega)
 rw[mul_add] at hy
 omega
def dcl(χ b x y L₁ M B V J h:ℕ):=
 B*(amv χ b (uFr M) L₁ x y h-J)+V*(amv χ b (uFi M) L₁ x y h-J)+uFp M*(amv χ b (uFo M) L₁ x y h-J)
def uFl(χ b x y L₁ M B V C J Z₁:ℕ):=
 let f:=dcl χ b x y L₁ M B V J
 decide (262144*C≤f 890∧f 890≤f 889+262144*Z₁) &&
  uFg χ b x y L₁ M B V C J Z₁ 0
theorem uFm{x y:ℕ}(ht:uFl χ b x y L₁ M B V C J Z₁=true)
  (hs:h₀≤890):uFg χ b x y L₁ M B V C J Z₁ h₀=true:=by
 simp only[uFl,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨ha,hb⟩,hc⟩:=ht
 by_cases hlo:h₀=0
 · rwa[hlo]
 rw[uFg,decide_eq_true_eq]
 by_cases hhi:h₀=890
 · rw[hhi,Nat.sub_self,zero_mul,Nat.sub_zero]
   exact ha
 have hh:h₀≤889:=by omega
 have he (i:ℕ):=(uFj χ b i L₁ x y h₀ (by omega) hh).net hh J
 let f:=dcl χ b x y L₁ M B V J
 have hq:(890-h₀)*f 889≤f h₀+(889-h₀)*f 890:=by
  have hm:=he (uFr M)
  have hn:=he (uFi M)
  have ho:=he (uFo M)
  unfold Chord at hm hn ho
  unfold f dcl
  nlinarith only[Nat.mul_le_mul_left B hm,Nat.mul_le_mul_left V hn,Nat.mul_le_mul_left (uFp M) ho]
 change f 890≤f 889+262144*Z₁ at hb
 change 262144*C≤f 890 at ha
 rw[Nat.mul_sub]
 apply Nat.sub_le_iff_le_add.mpr
 apply ha.trans
 change f 890≤f h₀+_
 have hz:=Nat.mul_le_mul_left (890-h₀) hb
 rw[show 890-h₀=889-h₀+1 by omega] at hz hq ⊢
 nlinarith only[hz,hq]
def uFv(χ b x y L₁ M B V C J Z₁:ℕ):=
 if Z₁=0 then uFg χ b x y L₁ M B V C J Z₁ 0
 else if uFl χ b x y L₁ M B V C J Z₁=true then true
 else aaq.check (uFg χ b x y L₁ M B V C J Z₁) 891
theorem uFw{x y:ℕ}(ht:uFv χ b x y L₁ M B V C J Z₁=true)
  (hl:L≤J)(hs:h₀≤890):cfM χ b u L h₀ L₁ x y M B V (C-(890-h₀)*Z₁):=by
 intro ι _ μ bal
 have hh:=bal.1 (uFr M)
 have hh':=bal.1 (uFi M)
 have hh₃:=bal.1 (uFo M)
 have hpay:uFg χ b x y L₁ M B V C J Z₁ h₀=true:=by
  rw[uFv] at ht
  split at ht
  next h=>
   simp only[uFg,h,mul_zero,tsub_zero,decide_eq_true_eq] at ht ⊢
   exact ht.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (uFk χ b (uFr M) L₁ x y h₀) _)) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (uFk χ b (uFi M) L₁ x y h₀) _))) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
    (uFk χ b (uFo M) L₁ x y h₀) _)))
  split at ht
  next he=>exact uFm he hs
  exact aaq.checked ht (Nat.lt_succ_of_le hs)
 rw[uFg,decide_eq_true_eq] at hpay
 exact hpay.trans (Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left B (show amv χ b (uFr M) L₁ x y h₀-J≤ ∑i,(uFr M-μ i) by omega))
  (Nat.mul_le_mul_left V (show amv χ b (uFi M) L₁ x y h₀-J≤ ∑i,(uFi M-μ i) by omega)))
  (Nat.mul_le_mul_left (uFp M) (show amv χ b (uFo M) L₁ x y h₀-J≤ ∑i,(uFo M-μ i) by omega)))
def uFt(χ b x y L₁ M B V C J Z₁:ℕ):=
 uFv χ b x y L₁ M B V C J Z₁ || decide (χ=31∧b=11∧M=9∧V=B∧Z₁=0∧262144*C≤B*(3145704-J-J))
theorem uFu{x y:ℕ}(ht:uFt χ b x y L₁ M B V C J Z₁=true)
  (hl:L≤J)(hs:h₀≤890):cfM χ b u L h₀ L₁ x y M B V (C-(890-h₀)*Z₁):=by
 rw[uFt,Bool.or_eq_true,decide_eq_true_eq] at ht
 rcases ht with ht|⟨rfl,rfl,rfl,rfl,rfl,hC⟩
 · exact uFw ht hl hs
 intro ι _ μ bal
 have hv:=bal.2 rfl rfl
 simp only[mul_zero,Nat.sub_zero,show uFr 9=9 by decide,show uFi 9=8 by decide,show uFp 9=0 by decide,zero_mul,add_zero]
 rw[←Nat.mul_add]
 exact hC.trans (Nat.mul_le_mul_left _ (by omega))
end aaa.adH
end
end
end TiltRates
section TiltMeter
section
noncomputable section
namespace aaa.adH
variable{ξ χ:ℕ}
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open aap Biv
variable{L₀ L₁ t₀ δ trim₀ trim₁ X₀:ℕ}
variable{M B C J V ξ χ Z₁ h₀:ℕ}
def aQI(b u a w _z p _t₀ r₀ L₁ y t j:ℕ):=
 min (min y (a-b-t))
  (min ((a+4*p-t-w)/3) ((a-b+4*(p-r₀)-(t-j)-(w-u))/3))
def nPs(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 let trim:=aQI b u a w z p t₀ r₀ L₁ (a+w-L₀) t j
 let U:=a+w-trim
 let v:=a-b+(w-u)-(U-L₁)
 decide (L₀≤U∧U-L₁≤a-b+(w-u)∧v≤trim) &&
  bhd a w z p trim t && bhd (a-b) (w-u) (z-t₀) (p-r₀) v (t-j) &&
  bhq b u a w z p t₀ r₀ trim v t j c
theorem uFf(ht:nPs b u a w z p t₀ r₀ L₀ L₁ m j c=true):
  ∃U,L₀≤U∧aav a w z p U m ≤
   c+aav (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold nPs at ht
 simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨⟨hu,hv,hy⟩,h₁⟩,h₂⟩,h⟩:=ht
 refine⟨_,hu,?_⟩
 have hm:=bhr hy (bhk h₁) (bhk h₂) h
 rwa[Nat.sub_sub_self hv] at hm
def nPQ(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if z=w∧p=w∧t₀=u∧r₀=u then
  Flat.bkk b u a w (a+w-L₀) L₁ t j c
 else nPs b u a w z p t₀ r₀ L₀ L₁ t j c
theorem uFs(hb:b≤a)(hu:u≤w)
  (ht:nPQ b u a w z p t₀ r₀ L₀ L₁ m j c=true)(hl:L₀<a+w):
  ∃U,L₀≤U∧aav a w z p U m ≤
   c+aav (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold nPQ at ht
 split at ht
 next hh=>
  obtain⟨hz,hp,ht₀,hr₀⟩:=hh
  subst z p t₀ r₀
  simp only[Flat.bkk,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hz,hx,hy⟩,hc⟩:=ht
  let localY:=Flat.bkf b u a w (a+w-L₀) m
  have hY:localY≤a+w-L₀:=min_le_left ..
  have hZ:b+u≤L₁+localY:=hz
  refine⟨a+w-localY,by omega,?_⟩
  have hq:=Flat.step_sound (Flat.bki hx) (Flat.bki hy) hc
  rw[show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
  exact hq
 exact uFf ht
def j9c(b u a w z p t₀ r₀ L₀ L₁ t j c:ℕ):=
 if a+w≤L₀ then
  decide (a-b+(w-u)≤L₀-L₁) && bhb b u a w z p t₀ r₀ t j c
 else nPQ b u a w z p t₀ r₀ L₀ L₁ t j c
theorem uFq(ha:b≤a)(hw:u≤w)
  (hf:j9c b u a w z p t₀ r₀ L₀ L₁ m j c=true):
  ∃U,L₀≤U∧aav a w z p U m ≤
   c+aav (a-b) (w-u) (z-t₀) (p-r₀) (U-L₁) (m-j):=by
 unfold j9c at hf
 split at hf
 next hz=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hf
  refine⟨L₀,le_rfl,?_⟩
  rw[bha hz,bha hf.1]
  exact bhc hf.2
 exact uFs ha hw hf (by omega)
/-- For each contact order we can enlarge the frame locally. The stock used
for the global dimension and the interpolation step keeps its original caps. -/
def uES(b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁:ℕ):=
 uFt χ b (L₀-L₁) (a-b+(w-u)) L₁ M B V C J Z₁ &&
 decide (5*ξ≤e∧b≤a∧u≤w∧t₀≤z∧r₀≤p∧L₁≤L₀) &&
 biL (a-b) (w-u) (z-t₀) (p-r₀) m &&
 aaq.check (fun j=>
  let test:=fun z' p' t' r'=>j9c b u a w z' p' t' r' L₀ L₁
   (f0m m e ξ j) j (δ+C-(B*(uFr M-j)+V*(uFi M-j)+uFp M*(uFo M-j)))
  decide ((B*(uFr M-j)+V*(uFi M-j)+uFp M*(uFo M-j))≤δ+C) &&
  (test z p t₀ r₀ ||
   (decide (p≤w∧r₀≤u) && biL (a-b) (w-u) (z-t₀) (w-u) m && test z w t₀ u) ||
   (decide (p≤w∧r₀≤u∧z≤w∧t₀≤u) && biL (a-b) (w-u) (w-u) (w-u) m && test w w u u)))
  (b+u+1)
theorem uET{L:ℕ}(h:uES b u a w z p L₀ t₀ r₀ L₁ m e δ M B C J V ξ χ Z₁=true)
  (hl:L≤J)(hheight:h₀≤890):hPh χ ξ b u a w z p L₀ t₀ r₀ L₁ m e (δ+(890-h₀)*Z₁) L h₀:=by
 unfold uES at h
 rw[Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨he,hξ,ha,hw,hz,hp,hL⟩,ht⟩,h⟩:=h
 refine⟨hξ,ha,hw,hz,hp,hL,M,B,V,C-(890-h₀)*Z₁,uFu he hl hheight,fun j hj=> ?_⟩
 have hx:=aaq.checked h (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hx
 rcases hx with ⟨hpay,(h₁|⟨⟨⟨h₁,h₂⟩,hh⟩,h₃⟩)|⟨⟨⟨h₁,h₂,h₃,h₄⟩,hh⟩,h₅⟩⟩
 · obtain⟨U,hu,hc⟩:=uFq ha hw h₁
   exact⟨U,z,p,t₀,r₀,hu,le_rfl,le_rfl,le_rfl,le_rfl,hz,hp,biM ht,by omega⟩
 · obtain⟨U,hu,hc⟩:=uFq ha hw h₃
   exact⟨U,z,w,t₀,u,hu,le_rfl,h₁,le_rfl,h₂,hz,hw,biM hh,by omega⟩
 · obtain⟨U,hu,hc⟩:=uFq ha hw h₅
   exact⟨U,w,w,u,u,hu,h₃,h₁,h₄,h₂,hw,hw,biM hh,by omega⟩
end aaa.adH
end
end
end TiltMeter
end
section
noncomputable section
namespace aaa.hNr
open aaa.adI aaa.adH aaa.aab MvPolynomial Finset Module
open abk.Geometry abk.agR
open aeP Raw aae
open scoped Classical
local notation "Coord" => Fin 4
structure hM8 where
 degree:ℕ
 index:ℕ
 arP:ℕ
 pair:ℕ
 slope:ℕ
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{F H:MvPolynomial Coord E}
 {A:hM8}{ω:Coord→ℕ}{r t:ℕ}{x:Shape}
def hM8.hNa(A:hM8)(F:MvPolynomial Coord E):Prop:=
 F.totalDegree≤A.degree∧idx F≤A.index∧bgm.bgp F≤A.arP ∧
  aeA F≤A.pair∧aTw F≤A.slope
def hM8.residual(A:hM8)(H:MvPolynomial Coord E):hM8:=
 ⟨A.degree-H.totalDegree,A.index-idx H,A.arP-bgm.bgp H,
  A.pair-aeA H,A.slope-aTw H⟩
def hM8.cells(A:hM8):=
 adH.tiles A.degree A.index A.arP A.pair A.slope
def aha(A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x<r)
def box(E:Type)[Field E](A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 restrictSupport E (↑(aha A ω r):Set Shape)
theorem a8c:x∈aha A ω r↔
  x.degree≤A.degree∧ord x≤A.index∧Finsupp.weight bgm.tag x≤A.arP ∧
  Finsupp.weight aag.tag x≤A.pair∧Finsupp.weight adH.slope x≤A.slope ∧
  Finsupp.weight ω x<r:=by
 rw[aha,mem_filter,hM8.cells,adH.afH,bgm.aem,aag.aem,adH.aei]
 tauto
theorem mem_box:F∈box E A ω r↔ ∀x∈F.support,x∈aha A ω r:=
 mem_restrictSupport_iff E
theorem bfC(hn:F≠0):
  F∈box E A ω r↔A.hNa F∧weightedTotalDegree ω F<r:=by
 rw[mem_box]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ω y)
   refine⟨⟨Finset.sup_le fun x hx=>(a8c.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.2.1,
    Finset.sup_le fun x hx=>(a8c.mp (h x hx)).2.2.2.2.1⟩,?_⟩
   rw[weightedTotalDegree,hg]
   exact(a8c.mp (h x hx)).2.2.2.2.2
 rintro ⟨⟨ha,hw,hz,hp,hs⟩,ht⟩ x hx
 exact a8c.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (agZ bgm.tag F _ hx).trans hz,(agZ aag.tag F _ hx).trans hp,
  (agZ adH.slope F _ hx).trans hs,(agZ ω F _ hx).trans_lt ht⟩
theorem aFB(E:Type)[Field E](A:hM8)(ω:Coord→ℕ):
  Monotone (box E A ω):=by
 intro r s hrs F hF
 exact mem_box.mpr fun x hx=>by
  obtain⟨hm,hn⟩:=(Finset.mem_filter.mp (mem_box.mp hF x hx))
  exact Finset.mem_filter.mpr ⟨hm,hn.trans_le hrs⟩
instance ftn:Module.Finite E (box E A ω r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem hNf(E:Type)[Field E](A:hM8)(ω:Coord→ℕ)(r:ℕ):
  finrank E (box E A ω r)=(aha A ω r).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
def view(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ)(r:ℕ):=
 (box E A ω r).map φ.toLinearMap
instance ah6:Module.Finite E (view φ A ω r):=by
 unfold view
 infer_instance
theorem hNe(hh:H≠0)(ha:A.hNa H):
  H*F∈box E A ω r↔F∈box E (A.residual H) ω (r-weightedTotalDegree ω H):=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[bfC (mul_ne_zero hh he),bfC he]
 unfold hM8.hNa hM8.residual at *
 simp only at *
 unfold idx bgm.bgp aeA aTw at *
 rw[totalDegree_mul_of_isDomain hh he,aia _ hh he,aia _ hh he,
  aia _ hh he,aia _ hh he,aia _ hh he]
 omega
theorem hNc(hp:principal φ H)(hh:H≠0)(ha:A.hNa H):
  box E A ω r⊓LinearMap.ker φ.toLinearMap =
   (box E (A.residual H) ω (r-weightedTotalDegree ω H)).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈box E A ω r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(hNe hh ha).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(hNe hh ha).mpr hG,dvd_mul_right _ G⟩
theorem hNj(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(r:ℕ):
  finrank E (view φ A ω r)+(aha (A.residual H) ω (r-weightedTotalDegree ω H)).card =
   (aha A ω r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E A ω r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hNc hp hh ha,ahM _ hx,
  hNf,hNf] at hg
 exact hg
def row(A:hM8)(ω:Coord→ℕ)(q t:ℕ):=
 A.cells.filter (fun x=>Finsupp.weight ω x+q=t)
theorem ahY(A:hM8)(ω:Coord→ℕ)(q t:ℕ):
  (aha A ω (t+1-q)).card=(aha A ω (t-q)).card+(row A ω q t).card:=by
 have he:aha A ω (t+1-q)=aha A ω (t-q) ∪ row A ω q t:=by
  ext x
  by_cases hx:x∈A.cells<;>simp[row,aha,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem ah8(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ):
  Monotone (view φ A ω):=fun _ _ hrs=>Submodule.map_mono (aFB E A ω hrs)
theorem ah9(φ:MvPolynomial Coord E →ₐ[E] L)(A:hM8)(ω:Coord→ℕ):
  view φ A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((bfC he).mp hF).2
 rw[hz,map_zero]
 exact zero_mem _
def increment(A B:hM8)(ω:Coord→ℕ)(q t:ℕ):=
 (row A ω 0 t).card-(row B ω q t).card
theorem ah7(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(t:ℕ):
  finrank E (view φ A ω (t+1))=finrank E (view φ A ω t)+
   increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 have hm:=Submodule.finrank_mono (ah8 φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=hNj (ω:=ω) hp hh ha t
 have h₂:=hNj (ω:=ω) hp hh ha (t+1)
 have he:=ahY A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 unfold increment
 omega
theorem hNl(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(t:ℕ):
  (row (A.residual H) ω (weightedTotalDegree ω H) t).card≤(row A ω 0 t).card:=by
 have hm:=Submodule.finrank_mono (ah8 φ A ω (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=hNj (ω:=ω) hp hh ha t
 have h₂:=hNj (ω:=ω) hp hh ha (t+1)
 have he:=ahY A ω 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 omega
def afq(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ)(t:ℕ):=
 aab.ahN l (view φ A ω t)
theorem ahW(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ):
  Monotone (afq φ l A ω):=fun _ _ ht=>afg le_rfl (ah8 φ A ω ht)
theorem ahX(φ:MvPolynomial Coord E →ₐ[E] L)(l:ℕ)(A:hM8)(ω:Coord→ℕ):
  afq φ l A ω 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afq,ah9] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance ahU {l:ℕ}:Module.Finite E (afq φ l A ω t):=ahP
theorem ahV(hp:principal φ H)(hh:H≠0)(ha:A.hNa H)(l t:ℕ):
  finrank E (afq φ l A ω (t+1))=finrank E (afq φ l A ω t)+
   (l+1)*increment A (A.residual H) ω (weightedTotalDegree ω H) t:=by
 rw[afq,afq,ahO,ahO,ah7 hp hh ha t,mul_add]
end aaa.hNr
end
namespace aaa.hNr
open Finset
open scoped Classical
def omitted(m y:ℕ):=
 let n:=min (m+1) y
 n*(2*y+1-n)/2
theorem nUd(m y:ℕ):
  2*(∑j∈range (m+1),(y-(m-j))) =
   min (m+1) y*(2*y+1-min (m+1) y):=by
 let n:=min (m+1) y
 have href: ∑j∈range (m+1),(y-(m-j))=∑j∈range (m+1),(y-j):=by
  simpa using sum_range_reflect (fun j=>y-j) (m+1)
 rw[href]
 have hs: ∑j∈range (m+1),(y-j)=∑j∈range n,(y-j):=by
  symm
  refine sum_subset (range_mono (min_le_left ..)) ?_
  intro j hj hn
  simp only[mem_range,not_lt,n] at hj hn
  omega
 rw[hs]
 exact aaa.aag.a4V (n:=n) fun j hj=>by have hn:n≤y:=min_le_right ..;omega
theorem nTO(m y:ℕ):
  ∑j∈range (m+1),(y-(m-j))=omitted m y:=by
 rw[omitted,←nUd,Nat.mul_comm,Nat.mul_div_cancel _ (by decide)]
/-- Six times the omitted column count up to a row-position cutoff. -/
def nTE(m y:ℕ):=
 let n:=min m y
 n*(n+1)*(3*y+1-n)+3*(m-n)*y*(y+1)
theorem uHT(m y:ℕ):
  (nTE m y:ℤ)=
   let n:ℤ:= ↑(min m y)
   n*(n+1)*(3*(y:ℤ)+1-n)+3*((m:ℤ)-n)*y*(y+1):=by
 unfold nTE
 have hm:min m y≤m:=min_le_left ..
 have hy:min m y≤3*y+1:=(min_le_right ..).trans (by omega)
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_sub hy,Nat.cast_ofNat,Nat.cast_one]
theorem uHU(m y:ℕ):
  nTE m y=6*∑i∈range m,omitted i y:=by
 induction m with
 | zero=>simp[nTE]
 | succ m ih=>
  rw[sum_range_succ,mul_add,←ih]
  apply Nat.cast_injective (R:=ℤ)
  simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,uHT]
  have h₀:=nUd m y
  rw[nTO] at h₀
  have ht:=congrArg (fun x:ℕ=>(x:ℤ)) h₀
  have hy:min (m+1) y≤2*y+1:=(min_le_right ..).trans (by omega)
  simp only[Nat.cast_mul,Nat.cast_sub hy,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at ht
  by_cases h:m<y
  · rw[min_eq_left (by omega:m+1≤y),min_eq_left h.le] at *
    simp only[Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
    linear_combination -3*ht
  · have hm:=Nat.le_of_not_gt h
    rw[min_eq_right (by omega:y≤m+1),min_eq_right hm] at *
    simp only[Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
    linear_combination -3*ht
def nTD(lo hi y:ℕ):=
 (nTE hi y-nTE lo y)/6
theorem nTH(lo hi y:ℕ)(h:lo≤hi):
  ∑i∈Ico lo hi,omitted i y=nTD lo hi y:=by
 unfold nTD
 rw[uHU,uHU,←Nat.mul_sub,Nat.mul_comm 6,Nat.mul_div_cancel _ (by decide)]
 have hsum:=sum_range_add_sum_Ico (omitted · y) h
 omega
end aaa.hNr
noncomputable section
namespace aaa.hNr
open aaa.adI aaa.Biv Finset abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{a w z p y q t:ℕ}{ω:Coord→ℕ}
def m5p(a w z p:ℕ)(ω:Coord→ℕ)(q t:ℕ):=
 (bgQ.ayn a w z p).filter (fun x=>Finsupp.weight ω x+q=t)
def uHY(a w z p y:ℕ)(ω:Coord→ℕ)(q t:ℕ):=
 (m5p a w z p ω q t).filter (fun x=>a+w-y<Finsupp.weight adH.slope x)
def nT3(w z p:ℕ)(aqL:ℕ→ℕ→ℕ)(q t:ℕ):=
 (aru w).filter (fun x=>x.2.2.1≤z∧x.2.1+x.2.2.1≤p∧aqL x.2.1 x.2.2.1+q=t)
theorem nT4{aqL:ℕ→ℕ→ℕ}{j c d s:ℕ}:
  (j,c,d,s)∈nT3 w z p aqL q t↔
   j+2*c+3*d+s=w∧d≤z∧c+d≤p∧aqL c d+q=t:=by
 rw[nT3,mem_filter,art]
def fuR(y:ℕ)(x:Cell):=
 y-(x.2.1+2*x.2.2.1+x.2.2.2)
theorem uHZ(n m:ℕ):
  ∑i∈range n,(if m≤ i then 1 else 0)=n-m:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih]
  split<;>omega
theorem nUb(ha:w≤a)(hy:y≤a-w)
  {aqL:ℕ→ℕ→ℕ}
  (hmark:∀i j c d,Finsupp.weight ω (vec i j c d)=aqL c d):
  (uHY a w z p y ω q t).card =
   ∑x∈nT3 w z p aqL q t,fuR y x:=by
 let f (x:Shape):=if x 3≤z∧x 2+x 3≤p∧Finsupp.weight ω x+q=t ∧
  a+w-y<Finsupp.weight adH.slope x then 1 else 0
 have he:uHY a w z p y ω q t =
   (adI.entries a w w).filter (fun x=>x 3≤z∧x 2+x 3≤p∧Finsupp.weight ω x+q=t ∧
    a+w-y<Finsupp.weight adH.slope x):=by
  ext x
  simp only[uHY,m5p,mem_filter,bgQ.inside,entry,ad8]
  constructor<;>intro h<;>omega
 have hcard:(uHY a w z p y ω q t).card =
   ∑x∈adI.entries a w w,f x:=by
  rw[he,card_filter]
 rw[hcard,nT3,sum_filter]
 refine aG8 a w _ _ fun j c d s h=> ?_
 have hs (i:ℕ):Finsupp.weight adH.slope (vec i j c d)=i+2*(j+c+d):=by
  rw[adH.aei,adW]
  simp[vec]
  omega
 simp only[f,hmark,hs]
 change (∑i∈range (a+1-(j+c+d)),
   if d≤z∧c+d≤p∧aqL c d+q=t∧a+w-y< i+2*(j+c+d) then 1 else 0) =
   if d≤z∧c+d≤p∧aqL c d+q=t then y-(c+2*d+s) else 0
 by_cases hq:d≤z∧c+d≤p∧aqL c d+q=t
 · have hw:2*(j+c+d)≤a+w-y:=by omega
   have hr (i:ℕ):(a+w-y< i+2*(j+c+d))=((a+w-y-2*(j+c+d))+1≤ i):=
    propext (by omega)
   simp only[←and_assoc,hq,true_and,hr,ite_true,uHZ]
   omega
 · have hz (i:ℕ):¬(d≤z∧c+d≤p∧aqL c d+q=t∧a+w-y< i+2*(j+c+d)):=
    fun h=>hq ⟨h.1,h.2.1,h.2.2.1⟩
   simp[hq,hz]
theorem nT2(ha:w≤a)(hy:y≤a-w)
  {aqL:ℕ→ℕ→ℕ}
  (hmark:∀i j c d,Finsupp.weight ω (vec i j c d)=aqL c d):
  (row ⟨a,w,z,p,a+w-y⟩ ω q t).card=(m5p a w z p ω q t).card -
   ∑x∈nT3 w z p aqL q t,fuR y x:=by
 rw[←nUb ha hy hmark]
 have hpart:m5p a w z p ω q t=
   row ⟨a,w,z,p,a+w-y⟩ ω q t ∪ uHY a w z p y ω q t:=by
  ext x
  by_cases hs:Finsupp.weight adH.slope x≤a+w-y
  · simp only[row,hM8.cells,adH.tiles,uHY,m5p,mem_union,mem_filter,
     hs,not_lt.mpr hs,true_and,and_false,or_false]
    tauto
  · simp only[row,hM8.cells,adH.tiles,uHY,m5p,mem_union,mem_filter,
     hs,lt_of_not_ge hs,false_and,and_false,false_or,and_true]
 have hdis:Disjoint (row ⟨a,w,z,p,a+w-y⟩ ω q t) (uHY a w z p y ω q t):=by
  rw[disjoint_left]
  intro x h₁ h₂
  simp only[row,hM8.cells,adH.tiles,uHY,m5p,mem_filter] at h₁ h₂
  omega
 conv=>rhs;lhs;rw[hpart,card_union_of_disjoint hdis]
 omega
end aaa.hNr
end
noncomputable section
namespace aaa.hNr
open aaa.adI aaa.adH aaa.aab MvPolynomial Finset Module
open aeP Raw aae abk.Geometry abk.agR abk.asb
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a w z q₀ l L₀ L₁ Lmax:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] L}{P:ahJ k}{ω:Coord→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => hM8.mk a w z q₀ Lmax
theorem mXa(H:ahI k):aTw (toE H)=aTw H:=by
 unfold aTw weightedTotalDegree
 rw[Raw.ahK]
theorem bhX(H:ahI k):adH.aeA (toE H)=adH.aeA H:=by
 unfold adH.aeA weightedTotalDegree
 rw[Raw.ahK]
theorem uHW(hP:P∈bgs k l a w z q₀ L₀)(hL:L₀≤Lmax)
  (hw:∀x:Shape,Finsupp.weight ω x≤ord x):
  aab.project k φ P∈afq φ l AB ω (w+1):=by
 obtain⟨hd,hf⟩:=bk1.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply mem_box.mpr
 intro x hx
 rw[Raw.ahK] at hx
 have h:=adH.afH.mp (adH.bk3.mp (hf i) _ hx)
 exact a8c.mpr ⟨h.1,h.2.1,(bgm.aem x).le.trans h.2.2.1,
  (aag.aem x).le.trans h.2.2.2.1,
  (adH.aei x).le.trans (h.2.2.2.2.trans hL),
  Nat.lt_succ_of_le ((hw x).trans h.2.1)⟩
theorem uH1{r t:ℕ}:
  afq φ l AB (aag.rate r) t≤aag.afr φ l a w z q₀ r t:=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine aag.afD.mpr fun x hx=> ?_
 obtain⟨ha,hw,hz,hp,_,ht⟩:=a8c.mp (mem_box.mp hF x hx)
 exact aag.afB.mpr ⟨ha,hw,(bgm.aem x).symm.le.trans hz,
  (aag.aem x).symm.le.trans hp,ht⟩
theorem mXi{t:ℕ}:
  afq φ l AB aab.ben t≤aab.bem φ l a w t:=by
 refine afg le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine aab.bes.mpr fun x hx=> ?_
 obtain⟨ha,hw,_,_,_,ht⟩:=a8c.mp (mem_box.mp hF x hx)
 exact aab.beo.mpr ⟨ha,hw,ht⟩
theorem uHX(r:ℕ)(x:Shape):
  Finsupp.weight (aag.rate r) x≤ord x:=by
 change aag.aqL r x≤ord x
 rw[aag.fR0,ad8]
 split<;>omega
theorem mXd(x:Shape):Finsupp.weight aab.ben x≤ord x:=by
 change aab.bep x≤ord x
 rw[aab.ber,ad8]
 omega
theorem mXf(H:MvPolynomial Coord E):
  weightedTotalDegree (aag.rate 2) H=2*aeA H:=by
 have hmark (x:Shape):Finsupp.weight (aag.rate 2) x=2*Finsupp.weight aag.tag x:=by
  change aag.aqL 2 x=_
  rw[aag.fR0,aag.aem,if_pos rfl]
  omega
 by_cases he:H=0
 · subst H
   simp[aeA,weightedTotalDegree]
 apply le_antisymm
 · apply Finset.sup_le
   intro x hx
   rw[hmark]
   exact Nat.mul_le_mul_left 2 (agZ aag.tag H x hx)
 obtain⟨x,hx,heq⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr he)
  (fun y=>Finsupp.weight aag.tag y)
 have hb:=agZ (aag.rate 2) H x hx
 rw[hmark,←heq] at hb
 exact hb
variable{F H R:ahI k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{π:ahJ k →ₗ[k] ahJ k}
 {χ ξ t₀ r₀ m e δ c:ℕ}{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem uH0(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H=t₀)(hQ:aeA H≤r₀)
  (hp₀:aeA H=r₀∨w-Raw.index H≤q₀-r₀)(hS:aTw H=L₁)
  (hL:L₀≤Lmax)(hω:∀x:Shape,Finsupp.weight ω x≤ord x)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:jYe χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment AB (hM8.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afq φ l AB ω (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤t₀∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS.le⟩)
 have h₁:=hPl hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hf₀:hM8.hNa AB (toE H):=by
  unfold hM8.hNa
  dsimp only
  rw[ajn,ajo,aag.bhY,bhX,mXa,hZ,hS]
  exact⟨hM.ajs.size,hM.ajs.width,hM.ajs.cap,hQ.trans hM.ajs.joint,hM.ajs.aOt.trans hL⟩
 have hr (t:ℕ):=ahV hφ (ajp hh.prime.ne_zero) hf₀ l t (ω:=ω)
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inl hZ) hp₀ (Or.inl hS) bgw
  (ahX φ l AB ω) (ahW φ l AB ω)
  (fun _=>ahU) (fun t _=>hr t)
  (fun P hP=>uHW (afg le_rfl bgv (bgw hP)) hL hω) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end aaa.hNr
end
end
section
namespace aaa
structure bdX where
 order:ℕ
 abh:ℕ
 gXi:ℕ
def bdX.bd0(M:ℕ):=
 if M=23 then 12 else if M=24 then 10 else if M=25 then 9 else if M=26 then 8 else if M=27 then 11 else 13
def bdX.hPt(M j:ℕ):=if 23≤M then (bdX.bd0 M-j)+(bdX.bd0 M-1-j) else if M=22 then 10-j else
 if M=21 then (8-j)+(10-j) else if M=20 then (7-j)+(9-j) else if M=19 then 10-j else if M=17 then 10-j else if M=16 then 10-j else if M=15 then 10-j else if M=18 then 9-j else M-j
def bdX.level(M L:ℕ):=
 if 23≤M then L+L else if M=22 then
  let excessLevel:ℕ:=L-13*(131071+890)
  L+max ((632*excessLevel+999)/1000) (13081+(400*excessLevel+999)/1000)
 else if M=21 then L+L else if M=20 then L+L else
  if M=19 then L+(632*L+999)/1000 else
  if M=17 then L+(632*(L-1558000)+999)/1000 else
  if M=16 then L+((L-1787000)+1)/2 else
  if M=15 then L+((L-1782000)+2)/3 else
  if M=18 then L+(500*(L-1538000)+999)/1000 else L
def bdX.aKV{ι:Type} [Fintype ι](v:bdX)(μ:ι→ℕ):=
 262144*v.gXi≤v.abh*∑i,bdX.hPt v.order (μ i)
end aaa
noncomputable section
namespace aaa.adH
variable{χ:bdX}{ξ:ℕ}
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
section
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure vuO(χ:bdX) (ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 aOt:L₁≤L₀
 high:∃n,m≤n∧aag.biy (a-b) (w-u) (z-t₀) (q₀-r₀) n
 aKP:∀j≤b+u, ∃U,L₀≤U ∧
  aav a w z q₀ U (f0m m e ξ j)+χ.abh*bdX.hPt χ.order j≤δ+χ.gXi +
   aav (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (f0m m e ξ j-j)
variable[Fintype ι]{δ L Ht:ℕ}
theorem vuQ[CharP k 2130706433](h:vuO χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
  (bal:χ.aKV μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (bmL pin msg (fun i=>f0m m e ξ (μ i)) H a w z q₀ L₀ d n):=by
 have fee:=h.aKP
 choose U hu hfee using fun i=>fee (μ i) (aHV hH (hp i).divides)
 let f (i:ι):=bmI H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (f0m m e ξ (μ i))
 let T (i:ι):=Image (pin i) (f0m m e ξ (μ i)) ⧸ bmO H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (U i-L₁) (f0m m e ξ (μ i))
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=atj k a w z q₀ L₀ d n)
  (W:=bmL pin msg (fun i=>f0m m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine bmH.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=bmK.mp (hh i)
   exact⟨G,hg⟩)
 rw[bln] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((atj k a w z q₀ L₀ d n).map (f i)) +
   χ.abh*bdX.hPt χ.order (μ i)≤δ+χ.gXi:=by
  have hv:=hPq h.limit m (μ i)
  obtain⟨u,hcap,hb⟩:=h.high
  have hcut:atj k a w z q₀ L₀ d n≤frame k a w z q₀ (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=bgr.mp (bgv hF)
   exact bgr.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans (hu i)⟩
  have hh':=bmJ (H:=H) hh
   h.size h.width h.cap h.joint (h.aOt.trans (hu i)) (hp i) hb (show f0m m e ξ (μ i)-μ i≤u by omega)
   (atj k a w z q₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 unfold bdX.aKV at bal
 have bound:=bal
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)
end
section
open aab
variable{P S U:ahJ k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
section
variable[Fintype ι][CharP k 2130706433]
theorem vuP(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:vuO χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:χ.aKV μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:biq l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   bip l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (bnt pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=bnm a w z q₀ L₀ (131071+h) (n+h*a)
 have h₂:=bns hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
 have h₃:=bjf hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=bjf hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=vuQ hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=bnv hh hD hM.size hM.width hM.cap hM.joint hM.aOt ht hp pin msg (fun i=>f0m m e ξ (μ i))
  (131071+h) (n+h*a)
 exact aaa.aab.aKV (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (bjx a w z q₀ L₀) (bjx (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure vuN(χ:bdX) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 ajs:vuO χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
 aaR:a≤l
 root:a≤L₀
 adu:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤ajr (131071+h) L m e
 extra:biq l a w z q₀ L₀ t₀ r₀ L₁ b u (ajr (131071+h) L m e) h δ c <
  bip l a w z q₀ L₀ t₀ r₀ L₁ b u (ajr (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem f0h(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:aeA H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:aTw H≤L₁)
  (hs:aTw H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.aKV μ)
  (hφ:principal φ (toE H))
  (hM:vuN χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afq φ l a w (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤t₀∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 have h₁:=vuP hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hr (t:ℕ):=ahV hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width) l t
 simp_rw [ajn,ajo] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs bgw
  (ahX φ l a w) (ahW φ l a w)
  (fun _=>ahU) (fun t _=>hr t)
  (fun P hP=>ahQ φ (bgt (afg le_rfl bgv (bgw hP)))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end
end
end aaa.adH
end
noncomputable section
namespace aaa.hNr
open aaa.adI aaa.adH aaa.aab MvPolynomial Finset Module
open aeP Raw aae abk.Geometry abk.agR abk.asb
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a w z q₀ l L₀ L₁ Lmax:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] L}{P:ahJ k}{ω:Coord→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => hM8.mk a w z q₀ Lmax
variable{F H R:ahI k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{π:ahJ k →ₗ[k] ahJ k}
 {χ:bdX}{ξ t₀ r₀ m e δ c:ℕ}{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem mXh(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:bgm.bgp H≤t₀)(hz₀:bgm.bgp H=t₀∨w-Raw.index H≤z-t₀)(hQ:aeA H≤r₀)
  (hp₀:aeA H=r₀∨w-Raw.index H≤q₀-r₀)(hS:aTw H=L₁)
  (hL:L₀≤Lmax)(hω:∀x:Shape,Finsupp.weight ω x≤ord x)
  (hp:∀P∈bgs k l a w z q₀ L₀,π P∈bgs k l a w z q₀ L₀)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.aKV μ)
  (hφ:principal φ (toE H))
  (hM:vuN χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment AB (hM8.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>f0m m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afq φ l AB ω (t+1)∧y≠0:=by
 have hh':=bgr.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧bgm.bgp H≤t₀∧aeA H≤r₀∧aTw H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS.le⟩)
 have h₁:=vuP hh hD hM.aaR hM.root hM.adu hh' hp hf hc hM.ajs bal hM.whole hM.extra
 have hf₀:hM8.hNa AB (toE H):=by
  unfold hM8.hNa
  dsimp only
  rw[ajn,ajo,aag.bhY,bhX,mXa,hS]
  exact⟨hM.ajs.size,hM.ajs.width,hZ.trans hM.ajs.cap,hQ.trans hM.ajs.joint,hM.ajs.aOt.trans hL⟩
 have hr (t:ℕ):=ahV hφ (ajp hh.prime.ne_zero) hf₀ l t (ω:=ω)
 obtain⟨t,hw,y,hy,hs,hn⟩:=bgu (ajw hφ hh) hz₀ hp₀ (Or.inl hS) bgw
  (ahX φ l AB ω) (ahW φ l AB ω)
  (fun _=>ahU) (fun t _=>hr t)
  (fun P hP=>uHW (afg le_rfl bgv (bgw hP)) hL hω) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨bgx h.1,h.2⟩
end aaa.hNr
end
end
section
noncomputable section
namespace aaa.aap.c6Y
open adI aab Biv
variable{a b c e g h i j l m p q u w y L δ:ℕ}
/-- Here g is the excess of the maximum slope of H over its total degree.
The y=0 case retains the original coupons, including wide boxes. -/
def aji(b u g y L h l a w m e δ c:ℕ):Prop:=
 if y=0 then aab.aji b u L h l a w m e δ c
 else adH.bgn b u L h l a w w w (a+w-y) u u (b+g) m e δ c
theorem aji.aay(hF:aji b u g y L h l a w m e δ c):b≤a∧u≤w:=by
 unfold aji at hF
 split at hF<;>exact⟨hF.ajs.size,hF.ajs.width⟩
def as3(b u g y a w l c i:ℕ)(x:aap.Block):Bool:=
 if y=0 then x.dZq b u a w l c i else
 let r:=a+w-y
 let t:=b+g
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤r∧a-b≤r-t∧(i=131962*b∨132167*b≤ i)∧132167*b≤j ∧
  e*(j+178276-131071-891)+j+131071*(a-b)≤m*178276) &&
 adH.ready a w w w r && adH.ready (a-b) (w-u) (w-u) (w-u) (r-t) &&
 adH.bkd b u a w w w r u u t l m e δ c i 891 &&
 adH.bkd b u a w w w r u u t l m e δ c (max i (132167*b)) 1096 &&
 adH.bkd b u a w w w r u u t l m e δ c j 891 &&
 adH.bkd b u a w w w r u u t l m e δ c j 1096 &&
 adH.bkl b u a w w w r u u t m e δ
private theorem dZp(hf:891≤h)(hh:h≤1096)(hline:aTy p q 891 h 1096)
  (hi:i=(131071+891)*b∨132167*b≤ i):
  aTy p q i (max i ((131071+h)*b)) (max i (132167*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071+891≤132167))]
   exact((aTy.fixed p q 131071).add hline).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132167 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact aTy.fixed ..
theorem dZo{z:aap.Block}(ht:a≤l)(hx:as3 b u g y a w l c i z=true)
  (hf:891≤h)(hh:h≤1096)(hl:i≤L)(hr:L≤z.top)(hd:(131071+h)*b≤L):
  Biv.allowed (131071+h) L z.depth z.scale ∧
  aji b u g y L h l a w z.depth z.scale z.charge c:=by
 unfold aji
 by_cases hy:y=0
 · rw[if_pos hy]
   apply aap.dZo ht _ hf hh hl hr hd
   simpa only[as3,if_pos hy] using hx
 rw[if_neg hy]
 rcases z with ⟨m,e,j,δ⟩
 simp only[as3,if_neg hy,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hL,hL',hi,hj,hk⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=adH.bkj hA
 obtain⟨hN,hG⟩:=adH.bkj hB
 change L≤j at hr
 have ha {x y:ℕ} (hlo:891≤y) (hhi:y≤1096) (hx:x≤j):
   Biv.allowed (131071+y) x m e:=by
  have hv:=Nat.mul_le_mul_left e (show x+178276-(131071+y)≤j+178276-131071-891 by omega)
  exact⟨by omega,(Nat.add_le_add hv hx).trans ((Nat.le_add_right ..).trans hk)⟩
 have hw:L+131071*(a-b)≤ajr (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178276-(131071+h)≤j+178276-131071-891 by omega)
  unfold ajr
  omega
 refine⟨ha hf hh hr,adH.bkm hm,ht,hL,hL',hw,?_⟩
 obtain⟨p,q,hp,hq⟩:=weights hf hh
 have hleft:=max_le hl hd
 have hj':=max_le (hl.trans hr) hj
 have hlow:=ha hf hh (hleft.trans hr)
 have htop:=ha hf hh le_rfl
 have hstep:891≤1096:=by decide
 have h₄:=adH.bkb.linear hp (dZp hf hh hq hi) hq
  (ha le_rfl hstep (hl.trans hr)) hlow (ha hstep le_rfl hj')
  (adH.bke hM hN hF hG h₀) (adH.bke hM hN hF hG h₁)
 have h₅:=adH.bkb.linear hp (aTy.fixed p q j) hq
  (ha le_rfl hstep le_rfl) htop (ha hstep le_rfl le_rfl)
  (adH.bke hM hN hF hG h₂) (adH.bke hM hN hF hG h₃)
 obtain⟨r,s,hrs,hline⟩:=weights hleft hr
 exact adH.bkb.linear hrs hline (aTy.fixed r s h) hlow (ha hf hh hr) htop h₄ h₅
end aaa.aap.c6Y
end
end
section
noncomputable section
namespace aaa.aap.c6Y
open Finset MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab
open scoped Classical Pointwise
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {a b c d e g h l m n u w y δ:ℕ}
 {H R:ahI k}{S:ajz k}{D:Polynomial k}
 {pin msg:ι→k}{μ:ι→ℕ}{bdr:ℕ→ℕ}
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
def agd(H:ahI k):=adH.aTw H-H.totalDegree
theorem c6Z(H:ahI k):agd H≤Raw.index H:=by
 unfold agd
 have:=(adH.aTr H).2
 omega
theorem aei(H:ahI k):adH.aTw H=H.totalDegree+agd H:=
 (Nat.add_sub_of_le (adH.aTr H).1).symm
/-- The support of a multiple must fit the residual trim y+g-u. -/
theorem vvd(hb:b≤a)(hu:u≤w)(h:b+g≤a+w-y)(hy:y≤a+w):
  a-b+(w-u)-(a+w-y-(b+g))=y+g-u:=by omega
def vvc(b u g y a w d n:ℕ):=
 if y=0 then aFJ (a-b) (w-u) (w-u) d n
 else adH.volume (a-b) (w-u) (w-u) (w-u) (a+w-y-(b+g)) d n
variable[Fintype ι][CharP k 2130706433]
theorem ajm(hh:Atom R H)(hD:0<D.natDegree)(S:ajz k)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:aji H.totalDegree (Raw.index H) (agd H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c):
  let d:=131071+D.natDegree
  let L:=altitude d H
  let n:=ajr d L m e+D.natDegree*a
  (l+1)*c+(l+1)*vvc H.totalDegree (Raw.index H) (agd H) y a w d (n-L) <
   finrank k (aKo pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d n):=by
 dsimp only[vvc]
 unfold aji at hM
 by_cases hy:y=0
 · rw[if_pos hy] at hM ⊢
   exact aab.ajm hh hD hM.aaS hM.small hM.aaR (S.aAn (l:=l))
    hf hc hM.ajs hM.whole hM.extra
 rw[if_neg hy] at hM ⊢
 obtain⟨hz,hq⟩:=adH.bh5 H
 have ht:H∈adH.frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H)
   (H.totalDegree+agd H):=adH.bgr.mpr ⟨le_rfl,le_rfl,hz,hq,(aei H).le⟩
 have hs:=adH.bgo hh hD hM.aaR hM.root hM.adu ht
  (adH.bic (l:=l) S) hf hc hM.ajs hM.whole hM.extra
 exact hs.trans_le (Submodule.finrank_mono adH.bgx)
/-- Only the interpolation space is trimmed. The roof, tower and increments
are exactly the ones used by the untrimmed auction. -/
theorem interpolate(hh:Atom R H)(hD:0<D.natDegree)(S:ajz k)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:aji H.totalDegree (Raw.index H) (agd H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃Y'∈ajy φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),Y'∈afq φ l a w (t+1)∧Y'≠0:=by
 unfold aji at hM
 split at hM
 · exact aab.interpolate hh hD (S.aAn (l:=l)) hf hc hφ hM ht
 obtain⟨hz,hq⟩:=adH.bh5 H
 exact adH.bh8 hh hD hz le_rfl hq le_rfl (aei H).le (.inl (aei H))
  (adH.bic (l:=l) S) hf hc hφ hM ht
end aaa.aap.c6Y
end
end
section
noncomputable section
namespace aaa.aap.c6Y
open Finset Module MvPolynomial adI Biv aae aab abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{F P:MvPolynomial Coord E}
 {a b u w l t s d n:ℕ}
/-- Coefficients satisfying the physical slope bound after scalar extension. -/
def cell(E:Type)[Field E](a w t:ℕ):=
 restrictSupport E (↑(adH.tiles a w w w t):Set Shape)
def clipped(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w t:ℕ):=
 (cell E a w t).map φ.toLinearMap
theorem ugb:F∈cell E a w t↔ ∀x∈F.support,x∈adH.tiles a w w w t:=
 mem_restrictSupport_iff E
instance finite_cell:Module.Finite E (cell E a w t):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance vvh:Module.Finite E (clipped φ a w t):=by
 unfold clipped
 infer_instance
theorem vvf(E:Type)[Field E](a w t:ℕ):
  finrank E (cell E a w t)=adH.count a w w w t:=by
 rw[cell,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
theorem vve:F∈cell E a w t↔F.totalDegree≤a∧idx F≤w∧adH.aTw F≤t:=by
 rw[ugb]
 constructor
 · intro h
   refine⟨Finset.sup_le fun x hx=>(adH.afH.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(adH.afH.mp (h x hx)).2.1,Finset.sup_le fun x hx=> ?_⟩
   rw[adH.aei]
   exact(adH.afH.mp (h x hx)).2.2.2.2
 rintro ⟨ha,hw,ht⟩ x hx
 have ho:ord x≤w:=(agZ Fin.val F _ hx).trans hw
 have hs:=(agZ adH.slope F _ hx).trans ht
 rw[adH.aei] at hs
 refine adH.afH.mpr ⟨(le_totalDegree hx).trans ha,ho,?_⟩
 rw[ad8] at ho
 omega
theorem ngr(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w t:ℕ):
  clipped φ a w t≤ahc φ a w (w+1):=by
 apply Submodule.map_mono
 intro F hF
 refine afC.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=adH.afH.mp (ugb.mp hF _ hx)
 exact afA.mpr ⟨ha,hw,by rw[aen];rw[ad8] at hw;omega⟩
theorem ucw(hh:P≠0)(hb:P.totalDegree≤a)(hu:idx P≤w)
  (ht:adH.aTw P≤t):
  P*F∈cell E a w t↔F∈cell E (a-P.totalDegree) (w-idx P) (t-adH.aTw P):=by
 by_cases hf:F=0
 · rw[hf,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[vve,vve,totalDegree_mul_of_isDomain hh hf,idx,adH.aTw,
  aia _ hh hf,aia _ hh hf]
 unfold idx adH.aTw at *
 omega
theorem vvg(hp:principal φ P)(hh:P≠0)(hb:P.totalDegree≤a)(hu:idx P≤w)
  (ht:adH.aTw P≤t):
  finrank E (clipped φ a w t)=adH.count a w w w t -
   adH.count (a-P.totalDegree) (w-idx P) (w-idx P) (w-idx P) (t-adH.aTw P):=by
 have hk:cell E a w t⊓LinearMap.ker φ.toLinearMap =
   (cell E (a-P.totalDegree) (w-idx P) (t-adH.aTw P)).map (LinearMap.mulLeft E P):=by
  ext F
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change F∈cell E a w t∧φ F=0↔_
  rw[hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact⟨G,(ucw hh hb hu ht).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact⟨(ucw hh hb hu ht).mpr hG,dvd_mul_right _ G⟩
 have hx:Function.Injective (LinearMap.mulLeft E P):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (cell E a w t)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hk,ahM _ hx,vvf,vvf] at hg
 exact Nat.eq_sub_of_add_eq hg
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H:ahI k}
theorem vvb(hp:principal φ (toE H))(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:Raw.index H≤w)(ht:H.totalDegree+agd H≤t)(l:ℕ):
  finrank E (aab.ahN l (clipped φ a w t))=(l+1)*(adH.count a w w w t -
   adH.count (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H)
    (t-(H.totalDegree+agd H))):=by
 have he:adH.aTw (toE H)=H.totalDegree+agd H:=by
  rw[←aei,adH.aTw,adH.aTw,weightedTotalDegree,Raw.ahK]
  rfl
 rw[ahO,vvg hp (Raw.ajp hh) ((Raw.ajn H).le.trans hb)
  ((Raw.ajo H).le.trans hu) (he.le.trans ht),Raw.ajn,Raw.ajo,he]
theorem jX0(φ:MvPolynomial Coord E →ₐ[E] Φ){P:ahJ k}
  (hp:P∈adH.bgs k l a w w w t):
  project k φ P∈aab.ahN l (clipped φ a w t):=by
 obtain⟨hd,hf⟩:=adH.bk1.mp hp
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),ugb.mpr ?_,rfl⟩
 intro x hx
 rw[Raw.ahK] at hx
 exact adH.bk3.mp (hf i) _ hx
theorem d2Y(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w t l:ℕ):
  aab.ahN l (clipped φ a w t)≤afq φ l a w (w+1):=
 afg le_rfl (ngr ..)
end aaa.aap.c6Y
end
end
section
noncomputable section
namespace aaa.aap.c6Y
open Finset Module MvPolynomial adI Biv aae aab abk.Geometry abk.agR Raw
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m y δ:ℕ}
 {ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{H R:ahI k}
 {S:ajz k}{D:Polynomial k}{π:ahJ k →ₗ[k] ahJ k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def effective(b u g y a w:ℕ):=
 adH.bjC a w w w (a+w-y) -
  adH.bjC (a-b) (w-u) (w-u) (w-u) (a+w-y-(b+g))
theorem jX2(hp:principal φ (toE H))(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:Raw.index H≤w)(ht:H.totalDegree+agd H≤a+w-y)
  (h₀:adH.ready a w w w (a+w-y)=true)
  (h₁:adH.ready (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H)
   (a+w-y-(H.totalDegree+agd H))=true)
  {U:Submodule E (Polynomial Φ)}(hU:U≤aab.ahN l (clipped φ a w (a+w-y))):
  finrank E U≤(l+1)*effective H.totalDegree (Raw.index H) (agd H) y a w:=by
 obtain⟨hm,hf⟩:=adH.bkj h₀
 obtain⟨hn,hg⟩:=adH.bkj h₁
 have h:=Submodule.finrank_mono hU
 rw[vvb hp hh hb hu ht l,←adH.bjD hf hm,←adH.bjD hg hn] at h
 exact h
/-- An arbitrary bound for every retained layer. The clipped bound may be used
on the initial layer alone, with the ordinary roof in all subsequent layers. -/
def dRW(φ:MvPolynomial Coord E →ₐ[E] Φ)(pin msg:ι→k)(μ:ι→ℕ)
  (H:ahI k)(D:Polynomial k)(π:ahJ k →ₗ[k] ahJ k)
  (l a w d n y c:ℕ):Prop:=
 ∃(last:ℕ) (cost:ℕ→ℕ),(∑r∈range last,cost r)≤(l+1)*c ∧
  (∀r<last,∀U:Submodule E (Polynomial Φ),U≤ajy φ pin msg μ H D π l a w d n r →
   U≤afq φ l a w (w+1)→(0<y→U≤aab.ahN l (clipped φ a w (a+w-y))) →
   finrank E U≤cost r) ∧
  (∀P∈ajy φ pin msg μ H D π l a w d n last,P∈afq φ l a w (w+1)→ P=0)
private theorem dRW.stop(hh:Atom R H)(hp:principal φ (toE H))
  (hL:dRW φ pin msg μ H D π l a w d n y c)
  {V:Submodule k (ahJ k)} [Module.Finite k V]
  (hv:V≤aKo pin msg μ H D π l a w d n)
  (hV:0<y→V≤adH.bgs k l a w w w (a+w-y))
  {extra:ℕ}(bound:∀last,(∀P∈axa V H l a w d n last,Polynomial.C H∣P) →
   finrank k (axa V H l a w d n last)≤extra)
  (hs:(l+1)*c+extra<finrank k V):False:=by
 obtain⟨last,cost,hc,hpay,hend⟩:=hL
 have hz:=ajw hp hh
 have hh':V≤aGB k l a w d n:=hv.trans ajl
 have hroof (P:ahJ k) (hP:P∈V):=ahQ φ (ajv (hh' hP))
 have hstop:∀P∈axa V H l a w d n last,Polynomial.C H∣P:=by
  intro P hP
  exact aLq hz (hend _ (aKv ⟨hv hP.1,hP.2⟩) (hroof _ hP.1))
 have hlim:∀r<last,aKI E (project k φ) (axa V H l a w d n r) (cost r):=by
  intro r hr t f hf hi
  let U:=aKz E (project k φ) (axa V H l a w d n r)
  have h₀:U≤ajy φ pin msg μ H D π l a w d n r:=
   Submodule.span_mono (Set.image_mono fun _ h=>⟨hv h.1,h.2⟩)
  have h₁:U≤afq φ l a w (w+1):=by
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact hroof _ hP.1
  have h₂:0<y→U≤aab.ahN l (clipped φ a w (a+w-y)):=by
   intro hy
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact jX0 φ (hV hy hP.1)
  letI:Module.Finite E U:=Submodule.finiteDimensional_of_le h₁
  have hx:Submodule.span E (Set.range fun i=>project k φ (f i))≤U:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact aKv (hf i)
  have ht:=Submodule.finrank_mono hx
  rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
  exact ht.trans (hpay r hr _ h₀ h₁ h₂)
 have hb:=aKJ hz hlim
 rw[aKN hh'] at hb
 exact hs.not_ge (hb.trans (Nat.add_le_add hc (bound _ hstop)))
variable[Fintype ι][CharP k 2130706433]
theorem cfD(hh:Atom R H)(hD:0<D.natDegree)(S:ajz k)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hp:principal φ (toE H))
  (hM:aji H.totalDegree (Raw.index H) (agd H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (hL:dRW φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   y c):False:=by
 unfold aji at hM
 split at hM
 next hy=>
  have hs:=aab.ajm hh hD hM.aaS hM.small hM.aaR (S.aAn (l:=l))
   hf hc hM.ajs hM.whole hM.extra
  exact hL.stop hh hp le_rfl (by omega) (fun _ h=>aKO ajl h) hs
 obtain⟨hz,hq⟩:=adH.bh5 H
 have ht:H∈adH.frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H)
   (H.totalDegree+agd H):=adH.bgr.mpr ⟨le_rfl,le_rfl,hz,hq,(aei H).le⟩
 have hs:=adH.bgo hh hD hM.aaR hM.root hM.adu ht
  (adH.bic (l:=l) S) hf hc hM.ajs hM.whole hM.extra
 exact hL.stop hh hp adH.bgx (fun _=>adH.bgw.trans (afg le_rfl adH.bgv))
  (fun _ h=>adH.bmW (.inr le_rfl) (.inr le_rfl) (.inl (aei H)) adH.bgw h) hs
end aaa.aap.c6Y
end
end
