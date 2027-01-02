import ProximityPrize.SubmissionLower.TiltCost7113
import ProximityPrize.SubmissionLower.LinearBigRow19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 32000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixBase
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Stream(k:Type) [Field k]:=ahI k→ahI k
def bm1(α:k):Stream k:=fun y=>xx 3+aGg α*y
def atom(α:k)(i h a b c d:ℕ):Stream k:=
 fun y=>bm1 α y^i*(aHr α).raw h a b c d
theorem m41(α:k)(i h a b c d j r e f g l:ℕ):
  atom α i h a b c d*atom α j r e f g l =
   atom α (i+j) (h+r) (a+e) (b+f) (c+g) (d+l):=by
 ext1 y
 rw[Pi.mul_apply,atom,atom,atom,pow_add,mul_mul_mul_comm,Jet.auK]
/-- At each power of the fourth derivative, control the degree, the number
of derivative factors, and four weighted sums of their exponents. -/
inductive Pack(α:k) (q g w l p r n:ℕ):Stream k→ Prop where
 | base (i h a b c d:ℕ) (hq:i+a+b+c+d≤q) (hg:i+b+c+d≤g)
   (hw:4*i+b+2*c+3*d≤w)(hl:i+d≤l)(hp:i+c+d≤p)
   (hr:2*i+c+2*d≤r)(hn:i<n):
   Pack α q g w l p r n (atom α i h a b c d)
 | zero:Pack α q g w l p r n 0
 | add {x y:Stream k}:Pack α q g w l p r n x→ Pack α q g w l p r n y→ Pack α q g w l p r n (x+y)
 | sub {x y:Stream k}:Pack α q g w l p r n x→ Pack α q g w l p r n y→ Pack α q g w l p r n (x-y)
variable{q' g g' w' l' p' r' n':ℕ}{x y:Stream k}
theorem Pack.mono(hx:Pack α q g w l p r n x)
  (hq:q≤q')(hg:g≤g')(hw:w≤w')(hl:l≤l')(hp:p≤p')
  (hr:r≤r')(hn:n≤n'):Pack α q' g' w' l' p' r' n' x:=by
 induction hx with
 | base=>exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 | zero=>exact .zero
 | add _ _ h₁ h₂=>exact .add h₁ h₂
 | sub _ _ h₁ h₂=>exact .sub h₁ h₂
theorem Pack.mul(hx:Pack α q g w l p r n x)(hy:Pack α q' g' w' l' p' r' n' y):
  Pack α (q+q') (g+g') (w+w') (l+l') (p+p') (r+r') (n+n'-1) (x*y):=by
 induction hx with
 | zero=>rw[zero_mul];exact .zero
 | add _ _ h₁ h₂=>rw[add_mul];exact .add h₁ h₂
 | sub _ _ h₁ h₂=>rw[sub_mul];exact .sub h₁ h₂
 | base=>
  induction hy with
  | zero=>rw[mul_zero];exact .zero
  | add _ _ h₁ h₂=>rw[mul_add];exact .add h₁ h₂
  | sub _ _ h₁ h₂=>rw[mul_sub];exact .sub h₁ h₂
  | base=>
   rw[m41]
   exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
def Lift(α:k)(i z:ℕ):Prop:=
 ∃x:Stream k,(∀y,aGg α^(5*i)∣x y) ∧
  Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) i
   (atom α i (4*i-z) z 0 0 0-x)
theorem ndN(α:k):Lift α 1 0:=by
 let v:Stream k:=0+atom α 0 0 1 0 0 0-atom α 0 1 0 1 0 0+atom α 0 2 0 0 1 0-atom α 0 3 0 0 0 1
 refine⟨atom α 1 (4-0) 0 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,bm1,aHr,Jet.raw,aGe]
   ring
 rw[show 4*1-0=4-0 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.zero) (.base 0 0 1 0 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 1 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 0 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 3 0 0 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem ndO(α:k):Lift α 1 1:=by
 let v:Stream k:=0+atom α 0 0 1 1 0 0-atom α 0 1 0 2 0 0+atom α 0 2 0 1 1 0-atom α 0 3 0 1 0 1
 refine⟨atom α 1 (4-1) 1 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*xx 1^1*xx 3^1+1*xx 0^1*y^1+1*aGg α^1*xx 2^1*xx 3^1+1*aGg α^1*xx 1^1*y^1+1*aGg α^2*xx 3^2+1*aGg α^2*xx 2^1*y^1+1*aGg α^3*xx 3^1*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,bm1,aHr,Jet.raw,aGe]
   ring
 rw[show 4*1-1=4-1 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.zero) (.base 0 0 1 1 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 2 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 3 0 1 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem ndP(α:k):Lift α 1 2:=by
 let v:Stream k:=0+atom α 0 0 1 2 0 0-atom α 0 1 0 3 0 0+atom α 0 2 0 2 1 0-atom α 0 2 1 1 0 1-atom α 0 2 1 1 0 1+atom α 0 1 2 0 0 1
 refine⟨atom α 1 (4-2) 2 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0-1*xx 1^2*xx 2^1+2*xx 0^1*xx 1^1*xx 3^1+1*xx 0^2*y^1-2*aGg α^1*xx 1^1*xx 2^2+1*aGg α^1*xx 1^2*xx 3^1+2*aGg α^1*xx 0^1*xx 2^1*xx 3^1+2*aGg α^1*xx 0^1*xx 1^1*y^1-1*aGg α^2*xx 2^3+1*aGg α^2*xx 1^2*y^1+2*aGg α^2*xx 0^1*xx 3^2+2*aGg α^2*xx 0^1*xx 2^1*y^1-1*aGg α^3*xx 2^2*xx 3^1+2*aGg α^3*xx 1^1*xx 3^2+2*aGg α^3*xx 1^1*xx 2^1*y^1+2*aGg α^3*xx 0^1*xx 3^1*y^1+1*aGg α^4*xx 2^1*xx 3^2+1*aGg α^4*xx 2^2*y^1+2*aGg α^4*xx 1^1*xx 3^1*y^1+1*aGg α^5*xx 3^3+2*aGg α^5*xx 2^1*xx 3^1*y^1+1*aGg α^6*xx 3^2*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,bm1,aHr,Jet.raw,aGe]
   ring
 rw[show 4*1-2=4-2 by decide,sub_sub_cancel]
 exact .add (.sub (.sub (.add (.sub (.add (.zero) (.base 0 0 1 2 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 3 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 0 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 1 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 2 1 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 0 0 1 Dp Dp Dp Dp Dp Dp Dp)
theorem ndQ(α:k):Lift α 1 3:=by
 let v:Stream k:=0+atom α 0 0 3 0 0 1-atom α 0 1 2 1 0 1-atom α 0 1 2 1 0 1-atom α 0 0 2 1 1 0-atom α 0 0 2 1 1 0+atom α 0 1 1 2 1 0+atom α 0 1 1 2 1 0+atom α 0 1 1 2 1 0-atom α 0 1 2 0 2 0+atom α 0 0 1 3 0 0-atom α 0 1 0 4 0 0
 refine⟨atom α 1 (4-3) 3 0 0 0-v,?_,?_⟩
 · intro y
   refine⟨0+1*xx 1^4-3*xx 0^1*xx 1^2*xx 2^1+1*xx 0^2*xx 2^2+2*xx 0^2*xx 1^1*xx 3^1+1*xx 0^3*y^1+1*aGg α^1*xx 1^3*xx 2^1-4*aGg α^1*xx 0^1*xx 1^1*xx 2^2+1*aGg α^1*xx 0^1*xx 1^2*xx 3^1+4*aGg α^1*xx 0^2*xx 2^1*xx 3^1+3*aGg α^1*xx 0^2*xx 1^1*y^1-2*aGg α^2*xx 1^2*xx 2^2+3*aGg α^2*xx 1^3*xx 3^1-1*aGg α^2*xx 0^1*xx 2^3+3*aGg α^2*xx 0^1*xx 1^2*y^1+3*aGg α^2*xx 0^2*xx 3^2+3*aGg α^2*xx 0^2*xx 2^1*y^1-3*aGg α^3*xx 1^1*xx 2^3+2*aGg α^3*xx 1^2*xx 2^1*xx 3^1+1*aGg α^3*xx 1^3*y^1+1*aGg α^3*xx 0^1*xx 2^2*xx 3^1+4*aGg α^3*xx 0^1*xx 1^1*xx 3^2+6*aGg α^3*xx 0^1*xx 1^1*xx 2^1*y^1+3*aGg α^3*xx 0^2*xx 3^1*y^1-1*aGg α^4*xx 2^4-3*aGg α^4*xx 1^1*xx 2^2*xx 3^1+4*aGg α^4*xx 1^2*xx 3^2+3*aGg α^4*xx 1^2*xx 2^1*y^1+5*aGg α^4*xx 0^1*xx 2^1*xx 3^2+3*aGg α^4*xx 0^1*xx 2^2*y^1+6*aGg α^4*xx 0^1*xx 1^1*xx 3^1*y^1-2*aGg α^5*xx 2^3*xx 3^1+3*aGg α^5*xx 1^1*xx 2^1*xx 3^2+3*aGg α^5*xx 1^1*xx 2^2*y^1+3*aGg α^5*xx 1^2*xx 3^1*y^1+3*aGg α^5*xx 0^1*xx 3^3+6*aGg α^5*xx 0^1*xx 2^1*xx 3^1*y^1+1*aGg α^6*xx 2^3*y^1+3*aGg α^6*xx 1^1*xx 3^3+6*aGg α^6*xx 1^1*xx 2^1*xx 3^1*y^1+3*aGg α^6*xx 0^1*xx 3^2*y^1+2*aGg α^7*xx 2^1*xx 3^3+3*aGg α^7*xx 2^2*xx 3^1*y^1+3*aGg α^7*xx 1^1*xx 3^2*y^1+1*aGg α^8*xx 3^4+3*aGg α^8*xx 2^1*xx 3^2*y^1+1*aGg α^9*xx 3^3*y^1,?_⟩
   simp only[v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,bm1,aHr,Jet.raw,aGe]
   ring
 rw[show 4*1-3=4-3 by decide,sub_sub_cancel]
 exact .sub (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.sub (.add (.zero) (.base 0 0 3 0 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 1 0 1 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 2 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 2 1 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 1 2 1 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 2 0 2 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 0 1 3 0 0 Dp Dp Dp Dp Dp Dp Dp)) (.base 0 1 0 4 0 0 Dp Dp Dp Dp Dp Dp Dp)
end aaa.adI.Mix
end
end PartP16MixBase
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixPower
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem Lift.join{u v:ℕ}(h:Lift α i z)(h':Lift α u v)(hz:z≤3*i)
  (hv:v≤3*u)(ha:z-2*i+(v-2*u)≤z+v-2*(i+u)):
  Lift α (i+u) (z+v):=by
 obtain⟨x,hx,he⟩:=h
 obtain⟨y,hy,hf⟩:=h'
 refine⟨x*y,?_,?_⟩
 · intro j
   rw[Pi.mul_apply,mul_add,pow_add]
   exact mul_dvd_mul (hx j) (hy j)
 have t:Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) (i+1) x:=by
  have h₀:Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) (i+1) (atom α i (4*i-z) z 0 0 0):=
   .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa only[sub_sub_cancel] using h₀.sub (he.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega))
 have s:Pack α (u+v) (u+v) (4*u) u (u+(v-2*u)) (2*u) (u+1) (atom α u (4*u-v) v 0 0 0):=
  .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 have ha:=(he.mul s).add ((t.mul hf).mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega))
 rw[sub_mul,mul_sub,sub_add_sub_cancel,m41,show 4*i-z+(4*u-v)=4*(i+u)-(z+v) by omega] at ha
 exact ha.mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem ndU(α:k)(hz:z≤3*i):Lift α i z:=by
 induction i generalizing z with
 | zero=>
  rw[show z=0 by omega]
  refine⟨atom α 0 0 0 0 0 0,fun _=>by simp,?_⟩
  rw[show 4*0-0=0 by decide,sub_self]
  exact .zero
 | succ i ih=>
  let j:=if 2*(i+1)<z then 3 else min 2 z
  have step (t:ℕ) (ht:t≤3):Lift α 1 t:=by
   interval_cases t
   · exact ndN _
   · exact ndO _
   · exact ndP _
   · exact ndQ _
  have hj:=step j (by unfold j;split<;>omega)
  have ht:z-j≤3*i∧j≤3*1∧z-j-2*i+(j-2*1)≤z-j+j-2*(i+1)∧z-j+j=z:=by
   unfold j;split<;>omega
  have hh:=(ih ht.1).join hj ht.1 ht.2.1 ht.2.2.1
  rwa[ht.2.2.2] at hh
end aaa.adI.Mix
end
end PartP16MixPower
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixTicket
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open asd.aQA
variable{S:Submodule k (Stream k)}{o:ℕ}
def block(q:ℕ)(F:ahI k):Stream k:=fun _=>homogeneousComponent q F
theorem ndY(F G:ahI k):block q (F+G)=block q F+block q G:=by
 ext1;simp only[block,map_add,Pi.add_apply]
theorem m43(F G:ahI k):block q (F-G)=block q F-block q G:=by
 ext1;simp only[block,map_sub,Pi.sub_apply]
theorem ndZ:block q (0:ahI k)=0:=by
 ext1;simp[block]
theorem m42(α:k)(h a b c d:ℕ)(he:a+b+c+d=q):
  block q ((aHr α).raw h a b c d)=atom α 0 h a b c d:=by
 ext1
 simp only[block,homogeneousComponent_of_mem (aGX ..),atom,pow_zero,one_mul]
 split<;>first | rfl | omega
theorem m46(ht:(aHr α).m40 s w t l p r F):
  Pack α q q w l p r 1 (block q F):=by
 induction ht with
 | zero=>rw[ndZ];exact .zero
 | add _ _ u v=>rw[ndY];exact u.add v
 | sub _ _ u v=>rw[m43];exact u.sub v
 | base h a b c d h₁ h₂ h₃ h₄ h₅ h₆=>
  by_cases he:a+b+c+d=q
  · rw[m42 _ _ _ _ _ _ he]
    exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  have hz:block q ((aHr α).raw h a b c d)=0:=by
   ext1
   simp only[block,homogeneousComponent_of_mem (aGX ..),Pi.zero_apply]
   split<;>first | rfl | omega
  rw[hz];exact .zero
theorem m45(ht:(aHr α).m40 s w t l p r F)
  (hs:∀h' a b c d,a+b+c+d=q→s≤b+2*c+3*d→ b+2*c+3*d≤w →
   (s=b+2*c+3*d→t≤c+2*d)→d≤l→c+d≤p→c+2*d≤r →
   atom α i (h+h') (o+a) b c d∈S):
  atom α i h o 0 0 0*block q F∈S:=by
 induction ht with
 | zero=>rw[ndZ,mul_zero];exact S.zero_mem
 | add _ _ u v=>rw[ndY,mul_add];exact S.add_mem u v
 | sub _ _ u v=>rw[m43,mul_sub];exact S.sub_mem u v
 | base h' a b c d h₁ h₂ h₃ h₄ h₅ h₆=>
  by_cases he:a+b+c+d=q
  · rw[m42 _ _ _ _ _ _ he,m41,Nat.add_zero,zero_add,zero_add,zero_add]
    exact hs _ _ _ _ _ he h₁ h₂ h₃ h₄ h₅ h₆
  have hz:block q ((aHr α).raw h' a b c d)=0:=by
   ext1
   simp only[block,homogeneousComponent_of_mem (aGX ..),Pi.zero_apply]
   split<;>first | rfl | omega
  rw[hz,mul_zero];exact S.zero_mem
theorem m44(hf:aGg α^m∣F)(y:ahI k):aGg α^m∣block q F y:=by
 rw[block,aGg,←map_pow,C_dvd_iff_dvd_coeff]
 rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hf
 intro x
 rw[coeff_homogeneousComponent]
 split
 · exact hf x
 exact dvd_zero _
theorem buy(α:k)(hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (hg:u=m0h a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))(h:ℕ):
  ∃G,aGg α^(a+u+h)∣G ∧
   (aHr α).m40 (b+2*c+3*d) w (c+2*d+1) l p r (G-(aHr α).raw h a b c d):=by
 obtain⟨v,hv,he⟩:=atI (adO α) hg
 have ht:(aHr α).m40 (3*d) (3*d) (2*d) d d (2*d) ((aHr α).raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
 have hm:=he.mul ht
 simp only[sub_mul,Jet.auK,zero_add,Nat.add_zero] at hm
 refine⟨v*(aHr α).raw h 0 0 0 d,?_,hm.expand (by omega) (by omega) (by omega) (by omega) (by omega)⟩
 rw[pow_add,Jet.raw]
 exact mul_dvd_mul hv (show(aHr α).t^h∣ _ by simp)
end aaa.adI.Mix
end
end PartP16MixTicket
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixTrade
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open asd.aQA
variable{S:Submodule k (Stream k)}{o g:ℕ}
theorem gV2(hi:g≤ i)(hz:z≤3*g)
  (ht:m≤5*g+o+u)(hf:aGg α^u∣F)
  (hp:Pack α q q w l p r 1 (block q F))
  (kill:∀x:Stream k,(∀y,aGg α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+z+o+q) (i+z+q) (4*i+w) (i+l) (i+(z-2*g)+p) (2*i+r) i x→x∈S):
  atom α i (4*g-z) (z+o) 0 0 0*block q F∈S:=by
 obtain⟨x,hx,he⟩:=ndU α hz
 have ha:Pack α (i-g+o) (i-g) (4*(i-g)) (i-g) (i-g) (2*(i-g)) (i-g+1)
   (atom α (i-g) 0 o 0 0 0):=
  .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 have hc:=low _ (((he.mul ha).mul hp).mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
 have hd:x*atom α (i-g) 0 o 0 0 0*block q F∈S:=by
  apply kill
  intro y
  refine(pow_dvd_pow _ ht).trans ?_
  rw[Pi.mul_apply,Pi.mul_apply,pow_add,pow_add]
  refine mul_dvd_mul (mul_dvd_mul (hx y) ?_) (m44 hf y)
  rw[atom,Jet.raw]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (adO α).first _) _) _) _) _) _
 rw[sub_mul,sub_mul,m41,Nat.add_sub_of_le hi,Nat.add_zero] at hc
 simpa only[sub_add_cancel] using S.add_mem hc hd
theorem ndT(hi:g≤ i)(hz:z≤3*g)
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (hg:u=m0h a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))
  (ht:m≤5*g+o+(a+u+h))
  (kill:∀x:Stream k,(∀y,aGg α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+z+o+(a+b+c+d)) (i+z+(a+b+c+d)) (4*i+w) (i+l) (i+(z-2*g)+p) (2*i+r) i x→x∈S)
  (hLi:∀h' a' b' c' d',a'+b'+c'+d'=a+b+c+d→ b+2*c+3*d≤b'+2*c'+3*d' →
   b'+2*c'+3*d'≤w→(b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   d'≤l→c'+d'≤p→c'+2*d'≤r →
   atom α i (4*g-z+h') (z+o+a') b' c' d'∈S):
  atom α i (4*g-z+h) (z+o+a) b c d∈S:=by
 obtain⟨F,hF,hn⟩:=buy α hw hd hc hr hg h
 have hg₀:(aHr α).m40 (b+2*c+3*d) w (c+2*d) l p r ((aHr α).raw h a b c d):=
  .base _ _ _ _ _ le_rfl hw (by omega) hd hc hr
 have hm:=(hn.expand le_rfl (Nat.le_succ _) le_rfl le_rfl le_rfl).add hg₀
 rw[sub_add_cancel] at hm
 have he:=gV2 hi hz ht hF (m46 (q:=a+b+c+d) hm) kill low
 have hL:=m45 (i:=i) (h:=4*g-z) (o:=z+o) (S:=S) (q:=a+b+c+d) hn hLi
 rw[m43,m42 _ _ _ _ _ _ rfl,mul_sub,m41,Nat.add_zero,zero_add,zero_add,zero_add] at hL
 simpa only[sub_sub_cancel] using S.sub_mem he hL
end aaa.adI.Mix
end
end PartP16MixTrade
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixCut
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open asd.aQA
variable{B g x y:ℕ}
structure Line where
 b:ℕ
 c:ℕ
 s:ℕ
 e:ℕ
 f:ℕ
 r:ℕ
namespace Line
def aaK(L:Line)(x y:ℕ):=
 m0h x L.b L.c L.s L.e (L.f-y) L.r
theorem mono(L:Line)(h:x≤y)(hu:v≤u):L.aaK x u≤L.aaK y v:=by
 unfold aaK m0h asd.bhn asd.aaK asd.limit
 dsimp only
 gcongr
theorem triple(L:Line):L.aaK x y≤3*x:=by
 exact(min_le_left ..).trans ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))
def agE(B x:ℕ):=min x (B-x)
def dcu(L:Line)(m B x g:ℕ):Prop:=
 ∃z,z≤3*g∧z≤agE B x∧z-2*g≤L.f ∧
  4*g-z+g≤ m-(x+L.aaK (agE B x) 0) ∧
  L.aaK (agE B x) 0≤L.aaK (agE B x-z) (z-2*g)
/-- Select a prefix on which an order-g product fits. -/
def test(L:Line)(B u t g z:ℕ):Bool:=
 decide (t+2*z≤B∧z-2*g≤L.f∧u≤L.aaK (min t (B-(t+2*z))) (z-2*g))
def trim(L:Line)(B u t g:ℕ):ℕ→ℕ
 | 0=>0
 | j+1=>if L.test B u t g (j+1) then j+1 else L.trim B u t g j
theorem trimmed(L:Line)(B u t g n:ℕ):
  L.trim B u t g n≤n∧(L.trim B u t g n=0∨L.test B u t g (L.trim B u t g n)):=by
 induction n with
 | zero=>exact⟨le_rfl,Or.inl rfl⟩
 | succ n ih=>
  rw[trim]
  split
  · exact⟨le_rfl,Or.inr ‹_›⟩
  exact⟨Nat.le_succ_of_le ih.1,ih.2⟩
def front(L:Line)(m B g:ℕ):=
 let u:=L.aaK m 0
 if 5*g+u≤ m then
  let t:=m-(5*g+u)
  t+1+L.trim B u t g (3*g)
 else 0
def back(m B g:ℕ):=(3*B+5*g+1-m)/2
theorem ndS(L:Line)(hx:x<L.front m B g):L.dcu m B x g:=by
 let u:=L.aaK m 0
 let t:=m-(5*g+u)
 have he:5*g+u≤ m∧x<t+1+L.trim B u t g (3*g):=by
  unfold front at hx
  dsimp only at hx
  split at hx
  · exact⟨‹_›,hx⟩
  omega
 have ht:t+5*g+u=m:=by unfold t;omega
 have h₀:=L.trimmed B u t g (3*g)
 have hm:L.aaK (agE B x) 0≤u:=L.mono (show agE B x≤ m by unfold agE;omega) le_rfl
 by_cases hv:x≤t
 · exact⟨0,by omega,by omega,by omega,by omega,by simp⟩
 let z:=L.trim B u t g (3*g)
 have hz:z≤3*g:=h₀.1
 have h₁:L.test B u t g z:=h₀.2.resolve_left (by omega)
 rw[test,decide_eq_true_eq] at h₁
 refine⟨x-t,by omega,by unfold agE;omega,by omega,by omega,hm.trans (h₁.2.2.trans ?_)⟩
 apply L.mono
 · unfold agE;omega
 omega
theorem ndR(L:Line)(hx:back m B g≤x)(hb:x≤B):L.dcu m B x g:=by
 have hh:L.aaK (agE B x) 0≤3*(B-x):=L.triple.trans (by unfold agE;omega)
 unfold back at hx
 exact⟨0,by omega,by omega,by omega,by omega,by simp⟩
end Line
end aaa.adI.Mix
end
end PartP16MixCut
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
section PartP16MixFee
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{B g x y:ℕ}
namespace Line
def tick(L:Line)(m B x g:ℕ):=
 if x<L.front m B g∨back m B g≤x then 1 else 0
def aln(L:Line)(m B x i:ℕ):= ∑j∈range i,L.tick m B x (j+1)
def agx(L:Line)(m B x i:ℕ):=
 m-(x+L.aaK (agE B x) 0)-L.aln m B x i
theorem choose(L:Line)(m i:ℕ)(hb:x≤B):
  ∃g,L.aln m B x i≤g∧g≤ i∧L.dcu m B x g:=by
 induction i with
 | zero=>
  exact⟨0,by simp[aln],le_rfl,0,le_rfl,by omega,by omega,by omega,by simp⟩
 | succ i ih=>
  obtain⟨g,hg,hi,hr⟩:=ih
  rw[aln,sum_range_succ,tick]
  unfold aln at hg
  split
  · rename_i h
    exact⟨i+1,by omega,le_rfl,h.elim L.ndS (fun hx=>L.ndR hx hb)⟩
  exact⟨g,by omega,by omega,hr⟩
theorem a5c(L:Line)(m i:ℕ)(hb:x≤B):
  L.agx m B x i+L.aln m B x i=m-(x+L.aaK (agE B x) 0):=by
 obtain⟨g,hg,_,z,_,_,_,hz,_⟩:=L.choose m i hb
 unfold agx
 omega
def ap9(L:Line)(m B n i:ℕ):=
 loop (fun j=>min n (L.front m B (j+1))+(n-max (L.front m B (j+1)) (back m B (j+1)))) i
theorem m0q(L:Line)(m B n i:ℕ):
  L.ap9 m B n i= ∑x∈range n,L.aln m B x i:=by
 rw[ap9,loop_eq]
 simp only[aln]
 rw[sum_comm (s:=range n)]
 refine sum_congr rfl fun j _=> ?_
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,tick,←ih]
  split<;>omega
end Line
variable{D W H P R K N:ℕ}
def aQ9(w l p r b c d:ℕ):Line:=
 ⟨b,c,w-(b+2*c+3*d),l-d,p-(c+d),r-(c+2*d)⟩
def due(i m w l p r K a b c d:ℕ):=
 (aQ9 w l p r b c d).agx m (K-2*(b+c+d)) a i
theorem exchange{S:Submodule k (Stream k)}
  (hw:b+2*c+3*d≤w)(hd:d≤l)(hc:c+d≤p)(hr:c+2*d≤r)
  (ht:a+b+c+d+(b+c+d)≤K)(hh:due i m w l p r K a b c d≤h)
  (kill:∀x:Stream k,(∀y,aGg α^m∣x y)→x∈S)
  (low:∀x,Pack α (i+a+b+c+d) (i+K-(a+b+c+d)) (4*i+w) (i+l) (i+p) (2*i+r) i x→x∈S)
  (hLi:∀h' a' b' c' d',a'+b'+c'+d'=a+b+c+d→ b+2*c+3*d≤b'+2*c'+3*d' →
   b'+2*c'+3*d'≤w→(b+2*c+3*d=b'+2*c'+3*d'→c+2*d<c'+2*d') →
   d'≤l→c'+d'≤p→c'+2*d'≤r→a'+b'+c'+d'+(b'+c'+d')≤K →
   atom α i h' a' b' c' d'∈S):
  atom α i h a b c d∈S:=by
 let L:=aQ9 w l p r b c d
 let B:=K-2*(b+c+d)
 let A:=Line.agE B a
 let o:=a-A
 obtain⟨g,hg,hi,z,hz,hA,hp,hx,he⟩:=L.choose m i (show a≤B by unfold B;omega)
 change z≤A at hA
 change z-2*g≤p-(c+d) at hp
 change m-(a+L.aaK A 0)-L.aln m B a i≤h at hh
 change 4*g-z+g≤ m-(a+L.aaK A 0) at hx
 change L.aaK A 0≤L.aaK (A-z) (z-2*g) at he
 have ha:A≤a∧A+2*(b+c+d)+a≤K:=by unfold A Line.agE B;omega
 have h₀:z+o+(A-z)=a:=by unfold o;omega
 have h₁:4*g-z+(h-(4*g-z))=h:=by omega
 have hu:L.aaK (A-z) (z-2*g)=asd.aQA.m0h (A-z) b c (w-(b+2*c+3*d)) (l-d)
   (p-(z-2*g)-(c+d)) (r-(c+2*d)):=by
  unfold L aQ9 Line.aaK
  dsimp only
  rw[show p-(c+d)-(z-2*g)=p-(z-2*g)-(c+d) by omega]
 rw[←h₁,←h₀]
 refine ndT hi hz hw hd (by omega) hr hu (by omega) kill (fun x hx=>low x ?_) ?_
 · exact hx.mono (by omega) (by omega) le_rfl le_rfl (by omega) le_rfl le_rfl
 intro h' a' b' c' d' ht' hw' hw'' he' hd' hc' hr'
 exact hLi _ _ _ _ _ (by omega) hw' hw'' he' hd' (by omega) hr' (by omega)
end aaa.adI.Mix
end
end PartP16MixFee
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
namespace aaa.adI.be3
def m5B(e f t:ℕ):=min (min e f) (min (f+min e f) t/2)
def m5A(e f t:ℕ):=min (f+min e f) t-m5B e f t
def m5C(b c s e f t:ℕ):=
 let r:=min e f
 min (min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))) (min (s+t) (s+(b+t)/2))
theorem ndW(e f t:ℕ):m5B e f t≤ m5A e f t:=by
 unfold m5A m5B
 omega
theorem ndV(i b c s e f p:ℕ):
  asd.aQA.m0h i b c s e f p =
  let t:=min (2*p) (p+min e c)
  let r:=m5B e f t
  let j:=m5A e f t
  let u:=m5C b c s e f t
  min (min (3*i) (2*i+r)) (min (i+j+r) u):=by
 have mid (x y r:ℕ):
   min (min (3*i) (2*i+r)) (min (i+x+r) (i+y)) =
    min (min (3*i) (2*i+min r (min (x+r) y/2)))
     (i+(min (x+r) y-min r (min (x+r) y/2))+min r (min (x+r) y/2)):=by
  have:=min_le_right r (min (x+r) y/2)
  omega
 dsimp only[asd.aQA.m0h,asd.bhn,asd.aaK,m5A,m5B,m5C]
 generalize asd.limit b c s (min e f)=v
 generalize min (2*p) (p+min e c)=t
 generalize min e f=r
 have ht:=mid f t r
 rw[←min_assoc (min (3*i) _) (i+_+_) _ , ←ht]
 simp only[min_assoc,min_left_comm,min_comm]
end aaa.adI.be3
section PartP16MixSum
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{B:ℕ}
namespace Line
open be3
def t₀(L:Line):=min (2*L.r) (L.r+min L.e L.c)
def small(L:Line):=m5B L.e L.f L.t₀
def middle(L:Line):=m5A L.e L.f L.t₀
def last(L:Line):=m5C L.b L.c L.s L.e L.f L.t₀
def left(L:Line)(m n:ℕ):=hMe m n L.small L.middle L.last
def right(L:Line)(m B n:ℕ):=hMp m B n L.small L.middle L.last
theorem aNY(L:Line)(x:ℕ):
  L.aaK x 0=min (min (3*x) (2*x+L.small)) (min (x+L.middle+L.small) L.last):=by
 unfold aaK
 rw[Nat.sub_zero]
 exact ndV ..
theorem aiI(L:Line)(m n:ℕ):
  L.left m n= ∑x∈range n,(m-(x+L.aaK x 0)):=by
 rw[left,hMh _ _ _ _ _ (show L.small≤L.middle from ndW ..)]
 simp only[aNY]
theorem ndX(L:Line)(m B n:ℕ):
  L.right m B n= ∑x∈range n,(m+x-(B+L.aaK x 0)):=by
 rw[right,reverse_eq _ _ _ _ _ _ (show L.small≤L.middle from ndW ..)]
 simp only[aNY]
def sum(L:Line)(m B n i:ℕ):=
 let t:=min n (B/2+1)
 let u:=B+1-t
 L.left m t+(L.right m B u-L.right m B (u-(n-t)))-L.ap9 m B n i
theorem sum_eq(L:Line)(m i:ℕ)(hn:n≤B+1):
  L.sum m B n i= ∑x∈range n,L.agx m B x i:=by
 let t:=min n (B/2+1)
 let u:=B+1-t
 have ht:t≤n:=min_le_left ..
 have hu:n-t≤u:=by unfold u;omega
 change L.left m t+(L.right m B u-L.right m B (u-(n-t)))-L.ap9 m B n i=_
 rw[aiI,ndX,ndX,hMn _ hu,m0q]
 suffices (∑x∈range t,(m-(x+L.aaK x 0))) +
   (∑x∈range (n-t),(m+(u-1-x)-(B+L.aaK (u-1-x) 0))) =
   ∑x∈range n,(m-(x+L.aaK (agE B x) 0)) by
  rw[this]
  have he (x:ℕ) (hx:x∈range n):=(L.a5c m i (show x≤B by rw[mem_range] at hx;omega)).symm
  rw[sum_congr rfl he,sum_add_distrib,Nat.add_sub_cancel]
 conv_rhs=>rw[←Nat.add_sub_of_le ht,sum_range_add]
 refine congrArg₂ Nat.add ?_ ?_
 · refine sum_congr rfl fun x hx=> ?_
   have he:agE B x=x:=by rw[mem_range] at hx;unfold agE;unfold t at hx;omega
   rw[he]
 refine sum_congr rfl fun x hx=> ?_
 rw[mem_range] at hx
 have h₁:agE B (t+x)=u-1-x:=by unfold agE;unfold u t at *;omega
 rw[h₁]
 unfold u
 omega
end Line
end aaa.adI.Mix
end
end PartP16MixSum
end
section
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixSpan
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
structure m5r where
 D:ℕ
 W:ℕ
 H:ℕ
 P:ℕ
 K:ℕ
 R:ℕ
 N:ℕ
 M:ℕ
 depth:ℕ
namespace m5r
/- Each admissible pair defines a lower set. For fixed i,b,c,d we can
   use a single pair for the whole a-row. Thus all reductions and earlier
   layers stay in that same lower set, and the outer induction is shared. -/
abbrev m2l:=ℕ×ℕ
def m2j(T:m5r):List m2l:=
 if T.W=103 then [(46,49),(43,53),(39,58)] else [(T.P,T.R)]
def bhC(T:m5r)(i c d:ℕ):=
 T.m2j.filter fun z=>decide (i+c+d≤z.1∧2*i+c+2*d≤z.2)
theorem m2d{T:m5r}{q:m2l}:
  q∈T.bhC i c d↔q∈T.m2j∧i+c+d≤q.1∧2*i+c+2*d≤q.2:=by
 simp only[bhC,List.mem_filter,decide_eq_true_eq]
def m2n(v:m2l→ℕ):List m2l→m2l
 | []=>(0,0)
 | z :: zs=>
  let y:=m2n v zs
  if zs=[]∨v z≤v y then z else y
theorem m4L(v:m2l→ℕ)(zs:List m2l)(hn:zs≠[]):
  m2n v zs∈zs:=by
 induction zs with
 | nil=>exact(hn rfl).elim
 | cons z zs ih=>
  rw[m2n]
  split
  · exact List.mem_cons_self
  · rename_i h
    exact List.mem_cons_of_mem _ (ih (fun he=>h (Or.inl he)))
def count(T:m5r)(i b c d:ℕ):=
 min (T.D+1-(i+b+c+d)) (T.K+1-2*(i+b+c+d))
def aBV(T:m5r)(i b c d:ℕ)(q:m2l):Line:=
 aQ9 (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) b c d
def m2w(T:m5r)(i b c d:ℕ)(q:m2l):=
 (T.aBV i b c d q).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i
def pick(T:m5r)(i b c d:ℕ):=
 m2n (T.m2w i b c d) (T.bhC i c d)
def Ok(T:m5r)(i a b c d:ℕ):=
 i≤T.N∧i+a+b+c+d≤T.D∧4*i+b+2*c+3*d≤T.W∧i+d≤T.H ∧
 i+c+d≤T.P∧2*i+c+2*d≤T.R∧2*i+a+b+c+d+(b+c+d)≤T.K∧T.bhC i c d≠[]
def agx(T:m5r)(i a b c d:ℕ):=
 let q:=T.pick i b c d
 due i T.M (T.W-4*i) (min T.H (q.2/2)-i) (min T.P q.1-i) (min T.R q.2-2*i) (T.K-2*i) a b c d
theorem m4M{S:Submodule k (Stream k)}{T:m5r}{q:m2l}
  (ok:T.Ok i a b c d)(hq:q∈T.bhC i c d)
  (ih:∀j,j< i→ ∀{a b c d h},T.Ok j a b c d→atom α j h a b c d∈S)
  {x:Stream k}(ht:Pack α (i+a+b+c+d) (i+(T.K-2*i)-(a+b+c+d)) (4*i+(T.W-4*i))
    (i+(min T.H (q.2/2)-i)) (i+(min T.P q.1-i)) (2*i+(min T.R q.2-2*i)) i x):x∈S:=by
 obtain⟨h₁,h₂,h₃⟩:=m2d.mp hq
 induction ht with
 | zero=>exact S.zero_mem
 | add _ _ h₁ h₂=>exact S.add_mem h₁ h₂
 | sub _ _ h₁ h₂=>exact S.sub_mem h₁ h₂
 | base j h a' b' c' d' _ _ _ _ _ _ hj=>
  apply ih j hj
  unfold Ok at *
  refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact List.ne_nil_of_mem (m2d.mpr ⟨h₁,by omega,by omega⟩)
variable{S:Submodule k (Stream k)}{T:m5r}
theorem reduce(kill:∀x:Stream k,(∀y,aGg α^T.M∣x y)→x∈S)
  (aKV:∀i h a b c d,T.Ok i a b c d→h<T.agx i a b c d→atom α i h a b c d∈S)
  (ok:T.Ok i a b c d):atom α i h a b c d∈S:=by
 induction i using Nat.strong_induction_on generalizing h a b c d with
 | ind i ih=>
  suffices ∀u v h a b c d,T.Ok i a b c d→T.W-(b+2*c+3*d)<u→T.R-(c+2*d)<v →
    atom α i h a b c d∈S from this (T.W+1) (T.R+1) _ _ _ _ _ ok (by omega) (by omega)
  clear ok h a b c d
  intro u
  induction u with
  | zero=>intros;omega
  | succ u hu=>
   intro v
   induction v with
   | zero=>intros;omega
   | succ v hv=>
    intro h a b c d ht he hf
    by_cases hh:h<T.agx i a b c d
    · exact aKV _ _ _ _ _ _ ht hh
    have h₀:T.Ok i a b c d:=ht
    let pt:=T.pick i b c d
    have sel:pt∈T.bhC i c d:=m4L _ _ ht.2.2.2.2.2.2.2
    obtain⟨hs₁,hs₂,hs₃⟩:=m2d.mp sel
    unfold Ok at ht
    change ¬h<due i T.M (T.W-4*i) (min T.H (pt.2/2)-i)
     (min T.P pt.1-i) (min T.R pt.2-2*i) (T.K-2*i) a b c d at hh
    refine exchange (by omega) (by omega) (by omega) (by omega) (by omega) (le_of_not_gt hh)
     kill (fun _ hx=>m4M h₀ sel ih hx) ?_
    intro h' a' b' c' d' hd hw hw' hr h₁ h₂ h₃ h₄
    have ht':T.Ok i a' b' c' d':=by
     unfold Ok
     refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
     exact List.ne_nil_of_mem (m2d.mpr ⟨hs₁,by omega,by omega⟩)
    by_cases hm:b+2*c+3*d=b'+2*c'+3*d'
    · exact hv _ _ _ _ _ ht' (by omega) (by omega)
    exact hu (T.R+1) _ _ _ _ _ ht' (by omega) (by omega)
end m5r
end aaa.adI.Mix
end
end PartP16MixSpan
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace m5r
variable{T:m5r}{x:Shape}
instance (T:m5r) (i a b c d:ℕ):Decidable (T.Ok i a b c d):=by
 unfold Ok
 infer_instance
def tiles(T:m5r)(i:ℕ):=(entries (T.D-i) (T.W-4*i) (T.H-i)).filter
 (fun x=>T.Ok i (x 0) (x 1) (x 2) (x 3))
theorem afH:x∈T.tiles i↔T.Ok i (x 0) (x 1) (x 2) (x 3):=by
 rw[tiles,mem_filter,entry,adW,ad8]
 unfold Ok
 by_cases hx:T.bhC i (x 2) (x 3)=[]<;>simp only[ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true]<;>omega
def charge(T:m5r)(i:ℕ)(x:Shape):=T.agx i (x 0) (x 1) (x 2) (x 3)
def aav(T:m5r)(i:ℕ):= ∑x∈T.tiles i,T.charge i x
def af6(T:m5r)(i:ℕ):=T.M*178276-(T.depth-1)*46109-i*132167
def size(T:m5r)(i:ℕ):= ∑x∈T.tiles i,(T.af6 i-132167*x.degree)
def clipped(T:m5r)(i:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if T.Ok i 0 b c d then f b c d else 0
theorem form(T:m5r)(i:ℕ)(F:Shape→ℕ)(f:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,T.Ok i 0 b c d →
   f b c d= ∑a∈range (T.count i b c d),F (vec a b c d)):
  rows (T.W-4*i) (T.H-i) (T.clipped i f)= ∑x∈T.tiles i,F x:=by
 rw[tiles,sum_filter]
 refine aG2 fun b c d _ _=> ?_
 have eq (a:ℕ):T.Ok i (vec a b c d 0) (vec a b c d 1) (vec a b c d 2) (vec a b c d 3)↔
   T.Ok i 0 b c d∧a<T.count i b c d:=by
  change T.Ok i a b c d↔_
  unfold Ok count
  by_cases hx:T.bhC i c d=[]<;>simp only[ne_eq,hx,not_true_eq_false,not_false_eq_true,and_false,false_and,and_true]<;>omega
 by_cases h:T.Ok i 0 b c d
 · rw[clipped,if_pos h,hs _ _ _ h]
   have hn:T.count i b c d≤(T.D-i)+1-(b+c+d):=by unfold count;omega
   refine Eq.trans ?_ (sum_subset (range_mono hn) ?_)
   · refine sum_congr rfl fun a ha=> ?_
     rw[if_pos ((eq a).mpr ⟨h,mem_range.mp ha⟩)]
   intro a ha he
   rw[if_neg (fun hx=>he (mem_range.mpr ((eq a).mp hx).2))]
 rw[clipped,if_neg h]
 exact(sum_eq_zero fun a _=>if_neg (fun hx=>h ((eq a).mp hx).1)).symm
def area(T:m5r)(i b c d:ℕ):=
 aOe (T.af6 i-(b+c+d)*132167) 132167 (T.count i b c d)
def cost(T:m5r)(i b c d:ℕ):=
 T.m2w i b c d (T.pick i b c d)
theorem blU(T:m5r)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.area i))=T.size i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 rw[area,aQb (by decide)]
 refine sum_congr rfl fun a _=> ?_
 rw[adW,←Nat.sub_add_eq]
 change T.af6 i-((b+c+d)*132167+a*132167)=T.af6 i-132167*(a+b+c+d)
 rw[show(b+c+d)*132167+a*132167=132167*(a+b+c+d) by ring]
theorem a5q(T:m5r)(i:ℕ):
  rows (T.W-4*i) (T.H-i) (T.clipped i (T.cost i))=T.aav i:=by
 refine T.form i _ _ ?_
 intro b c d hw
 change (T.aBV i b c d (T.pick i b c d)).sum T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i=_
 exact Line.sum_eq _ _ _ (by unfold count;omega)
def m2y(T:m5r)(i:ℕ)(f:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤T.H-i then
  loop (fun c=>loop (fun b=>T.clipped i f b c d) (T.W-4*i-3*d-2*c+1))
   ((T.W-4*i-3*d)/2+1) else 0
end m5r
end aaa.adI.Mix
end
end PartP16MixRows
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixModel
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace m5r
variable{T:m5r}{x:Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
abbrev Output(α:k) (m:ℕ):=ahI k→Image α m
def record(α:k)(m:ℕ):Stream k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.proj y)
def bhv(α:k)(m i:ℕ):ahI k →ₗ[k] Output α m:=
 LinearMap.pi fun y=>(project α m).comp (LinearMap.mulLeft k (bm1 α y^i))
def keys(T:m5r):=(range (T.N+1)).sigma fun i=>
 (T.tiles i).sigma fun x=>range (T.charge i x)
theorem bfU(T:m5r):T.keys.card= ∑i∈range (T.N+1),T.aav i:=by
 simp[keys,card_sigma,aav]
def col(α:k)(T:m5r)(j: ↥T.keys):=
 let x:=j.val.2.1
 record α T.M (atom α j.val.1 j.val.2.2 (x 0) (x 1) (x 2) (x 3))
def ayn(α:k)(T:m5r):Submodule k (Output α T.M):=
 Submodule.span k (Set.range (col α T))
instance m3W:Module.Finite k (ayn α T):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bound(α:k)(T:m5r):
  finrank k (ayn α T)≤ ∑i∈range (T.N+1),T.aav i:=by
 rw[ayn,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bf6(α:k)(h:ℕ)(ht:T.Ok i a b c d):
  bhv α T.M i ((aHr α).raw h a b c d)∈ayn α T:=by
 let S:=(ayn α T).comap (record α T.M)
 have kill (x:Stream k) (hx:∀y,aGg α^T.M∣x y):x∈S:=by
  change record α T.M x∈ayn α T
  have hz:record α T.M x=0:=by
   ext1 y
   exact aGV.mpr (hx y)
  rw[hz]
  exact Submodule.zero_mem _
 have aKV (j h a b c d:ℕ) (ok:T.Ok j a b c d) (hh:h<T.agx j a b c d):
   atom α j h a b c d∈S:=by
  have hm:(⟨j,⟨vec a b c d,h⟩⟩:Σ _:ℕ,Σ _:Shape,ℕ)∈T.keys:=
   mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ok.1),
    mem_sigma.mpr ⟨afH.mpr ok,mem_range.mpr hh⟩⟩
  change record α T.M (atom α j h a b c d)∈Submodule.span k (Set.range (col α T))
  exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,hm⟩,rfl⟩)
 exact reduce (h:=h) kill aKV ht
theorem bf7(α:k)(h:ℕ)(ht:T.Ok i a b c d)(P:Polynomial k):
  bhv α T.M i (cc P*(aHr α).raw h a b c d)∈ayn α T:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h ht)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial j x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(ht:T.Ok i a b c d)(P:Polynomial k):
  bhv α T.M i (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   ayn α T:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun j hj=> ?_
 have h₀:j≤a:=Nat.le_of_lt_succ (mem_range.mp hj)
 have h₁:T.Ok i j b c d:=by
  have hc₁:=ht.2.2.2.2.2.2.2
  unfold Ok at *
  refine⟨?_,?_,?_,?_,?_,?_,?_,hc₁⟩<;>omega
 have he:=bf7 α 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
 simp only[aHr,Jet.raw,pow_zero,one_mul] at he
 convert he using 2
 ring
theorem bfW(α β:k)(hx:x∈T.tiles i)(P:Polynomial k):
  bhv α T.M i (aHn α β (monomial x P))∈ayn α T:=by
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β (afH.mp hx) (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change bhv α T.M i (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def d3f(k:Type)[Field k](T:m5r)(i:ℕ):=
 aG5 k (T.tiles i) (fun x=>T.af6 i-132167*x.degree)
instance m3X:Module.Finite k (d3f k T i):=aHg
theorem bfH:
  d3f k T i≤awu k (T.D-i) (T.W-4*i) (T.H-i) 132167 (T.af6 i):=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem bcQ(α β:k)(hF:F∈d3f k T i):
  bhv α T.M i (aHn α β F)∈ayn α T:=by
 rw[F.as_sum,map_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β (aG7.mp hF x hx).1 _
end m5r
end aaa.adI.Mix
end
end PartP16MixModel
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The degree ceilings reserve the height needed for all earlier derivatives. -/
section PartP16MixPick
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.Mix
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G:ahI k}{α β:k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace m5r
variable{T:m5r}
abbrev r5A(k:Type) [Field k] (T:m5r):=
 ∀i:Fin (T.N+1), ↥(d3f k T i.val)
theorem dimension(k:Type)[Field k](T:m5r):
  finrank k (r5A k T)= ∑i∈range (T.N+1),T.size i:=by
 letI:∀i:Fin (T.N+1),Module.Free k ↥(d3f k T i.val):=
  fun i=>Module.Free.of_divisionRing k ↥(d3f k T i.val)
 letI:∀i:Fin (T.N+1),Module.Finite k ↥(d3f k T i.val):=fun _=>inferInstance
 unfold r5A
 rw[Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range T.size]
 exact sum_congr rfl fun _ _=>aG6 ..
def send(α β:k)(T:m5r):r5A k T →ₗ[k] Output α T.M:=
 ∑i:Fin (T.N+1),(bhv α T.M i.val).comp ((transfer α β).comp
   ((d3f k T i.val).subtype.comp (LinearMap.proj i)))
theorem uLf(α β:k)(v:r5A k T)(y:ahI k):
  send α β T v y=project α T.M (∑i:Fin (T.N+1),
   (xx 3+aGg α*y)^i.val*aHn α β (v i).val):=by
 rw[send,LinearMap.sum_apply,Finset.sum_apply,map_sum]
 exact sum_congr rfl fun _ _=>rfl
theorem sent(α β:k)(T:m5r):
  (⊤ : Submodule k (r5A k T)).map (send α β T)≤ayn α T:=by
 rintro _ ⟨v,_,rfl⟩
 rw[send,LinearMap.sum_apply]
 exact Submodule.sum_mem _ fun i _=>bcQ α β (v i).property
theorem hLm(α β:k)(T:m5r):
  finrank k ↥((⊤ : Submodule k (r5A k T)).map (send α β T))≤ ∑i∈range (T.N+1),T.aav i:=
 (Submodule.finrank_mono (sent α β T)).trans (bound _ _)
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144)
  (bhu:262144*(∑i∈range (T.N+1),T.aav i) < ∑i∈range (T.N+1),T.size i):
  ∃V:Fin (T.N+1)→ahI k,(∀i:Fin (T.N+1),V i∈d3f k T i.val)∧(∃i,V i≠0) ∧
   ∀a (y:ahI k),aGg (pin a)^T.M∣ ∑i:Fin (T.N+1),
    (xx 3+aGg (pin a)*y)^i.val*aHn (pin a) (msg a) (V i):=by
 by_contra he
 have hk (v:r5A k T) (_:v∈(⊤ : Submodule k (r5A k T)))
   (hv:∀a,send (pin a) (msg a) T v=0):v∈(⊥ : Submodule k (r5A k T)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨fun i=>(v i).val,fun i=>(v i).property,?_,?_⟩
  · by_contra! h
    exact h₀ (funext fun i=>Subtype.ext (h i))
  intro a y
  have H:=congrFun (hv a) y
  rwa[uLf,Pi.zero_apply,aGV] at H
 let:∀a:ι,Module k (Output (pin a) T.M):=
  fun a=>inferInstanceAs (Module k (Output (pin a) T.M))
 have H:=aHb (k:=k) (M:=r5A k T) (V:=⊤) (W:=⊥) (I:=ι)
  (P:=fun a=>Output (pin a) T.M) (fun a=>send (pin a) (msg a) T) hk
 simp only[finrank_bot,Nat.add_zero,finrank_top,dimension] at H
 have ht:=H.trans (sum_le_sum (fun a _=>hLm (pin a) (msg a) T))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 exact bhu.not_ge ht
end m5r
end aaa.adI.Mix
end
end PartP16MixPick
end
section
/- Row aggregation follows the mixed interpolation code in MixTable18,
   adapted from espitau's Proximity Prize submission #1015. -/
noncomputable section
namespace aaa.adI.Mix.m5r
open Finset Raw aae
def m5H:m5r:=⟨184,94,26,49,232,52,17,137,3⟩
def m5G:m5r:=⟨141,74,20,34,178,40,18,105,2⟩
def m5F:m5r:=⟨97,50,14,25,122,28,8,72,1⟩
end aaa.adI.Mix.m5r
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace mZK
namespace Scalar
open Finset
/-- Positive parts along an arithmetic progression, starting one step in. -/
def tail(i s x:ℕ):= ∑j∈range i,(x-s*(j+1))
theorem single(i x:ℕ):
  2*tail i 1 (x+1)+qt (x-i)=qt x:=by
 induction i with
 | zero=>simp[tail]
 | succ i ih=>
  unfold tail at *
  rw[sum_range_succ,one_mul]
  by_cases h:i<x
  · rw[show x-i=(x-i.succ)+1 by omega] at ih
    rw[show x+1-(i+1)=(x-i.succ)+1 by omega]
    unfold qt at *
    linarith only[ih]
  · rw[show x-i=0 by omega] at ih
    rw[show x-i.succ=0 by omega,show x+1-(i+1)=0 by omega,Nat.add_zero]
    exact ih
/-- In the last incomplete group of five, the error is at most six.
Every full group telescopes exactly. -/
theorem m0p(i x:ℕ):
  ∃e:ℕ,e≤6∧(0<x-5*i→e=0) ∧
   10*tail i 5 x+(x-5*i)*(x-5*i)+5*x=x*x+5*(x-5*i)+e:=by
 induction i with
 | zero=>refine⟨0,by decide,fun _=>rfl,by simp[tail]⟩
 | succ i ih=>
  obtain⟨e,he,hex,h⟩:=ih
  unfold tail at *
  rw[sum_range_succ]
  have hs:x-5*(i+1)=x-5*i-5:=by omega
  change ∃e:ℕ,e≤6∧(0<x-5*(i+1)→e=0) ∧
   10*((∑j∈range i,(x-5*(j+1)))+(x-5*(i+1))) +
    (x-5*(i+1))*(x-5*(i+1))+5*x=x*x+5*(x-5*(i+1))+e
  rw[hs]
  generalize x-5*i=n at *
  by_cases h₀:n=0
  · subst n
    exact⟨e,he,by omega,by simpa using h⟩
  have:e=0:=hex (by omega)
  subst e
  by_cases h₅:5≤n
  · refine⟨0,by decide,fun _=>rfl, ?_⟩
    rw[show n=n-5+5 by omega] at h
    linarith only[h]
  · refine⟨5*n-n*n, ?_,by omega, ?_⟩
    · interval_cases n<;>decide
    have hn:=Nat.mul_le_mul_right n (show n≤5 by omega)
    rw[show n-5=0 by omega]
    omega
theorem fsB(i yPeak:ℕ)(hy:yPeak≤ i):
  2*(∑j∈range i,min (j+1) yPeak)+yPeak*yPeak=2*i*yPeak+yPeak:=by
 rcases Nat.eq_zero_or_pos yPeak with h|h
 · simp[h]
 have hs:=single i (yPeak-1)
 rw[show yPeak-1-i=0 by omega,show yPeak-1+1=yPeak by omega] at hs
 have ht:qt (yPeak-1)+yPeak=yPeak*yPeak:=by
  unfold qt
  generalize hk:yPeak-1=k
  rw[show yPeak=k+1 by omega]
  ring
 have he:(∑j∈range i,min (j+1) yPeak)+tail i 1 yPeak=i*yPeak:=by
  unfold tail
  rw[←sum_add_distrib]
  calc
   _= ∑_j∈range i,yPeak:=sum_congr rfl (by intros;omega)
   _=_:=by simp
 rw[show qt 0=0 by rfl] at hs
 linarith only[hs,ht,he]
theorem aAd(i:ℕ):2*(∑j∈range i,(j+1))=i*(i+1):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[sum_range_succ]
  linarith only[ih]
theorem falling(l x:ℕ):
  2*(∑a∈range l,(x-a))≤qt x:=by
 have eq:(∑a∈range l,(x-a))=tail l 1 (x+1):=by
  unfold tail
  exact sum_congr rfl fun _ _=>by omega
 rw[eq]
 exact(Nat.le_add_right _ _).trans (single l x).le
theorem gxA(l x:ℕ):
  2*(∑a∈range l,(a-x))=qt (l-1-x):=by
 induction l with
 | zero=>simp[qt]
 | succ l ih=>
  rw[sum_range_succ]
  by_cases h:l≤x
  · rw[show l-x=0 by omega,Nat.add_zero,show l+1-1-x=l-1-x by omega]
    exact ih
  · rw[show l+1-1-x=l-1-x+1 by omega,show l-x=l-1-x+1 by omega]
    unfold qt at *
    linarith only[ih]
def penalty(i h k:ℕ):=
  5*qt h+(h+1-5*i)*(h+1-5*i)+5*(h+1)+2*(k*k+5*(k-5*i))+18
def aqm(i h k:ℕ):=
  5*qt (h-i)+(h+1)*(h+1)+5*(h+1-5*i)+2*((k-5*i)*(k-5*i)+5*k)
/-- Sum the prefix discounts.  The incomplete terminal groups in the two
step-five progressions cost at most 6 + 2*6 in the scaled inequality. -/
theorem m0n(i U yPeak h k gap fail:ℕ)(F:ℕ→ℕ)(hy:yPeak≤ i)
  (hj:∀j,1≤j→j≤ i →
   2*(U+1+min j yPeak)+(h+1-5*j) ≤
    2*F j+(h+1-j)+2*(k-5*j)+2*gap+6*j+2*526*fail):
  aqm i h k+10*yPeak+20*i*(U+1+yPeak) ≤
   20*(∑j∈range i,F (j+1))+penalty i h k +
   30*i*(i+1)+10*yPeak*yPeak+20*i*(gap+526*fail):=by
 have hs:=sum_le_sum (s:=range i)
  (fun j hj'=>hj (j+1) (by omega) (mem_range.mp hj'))
 have hu:=single i h
 obtain⟨a,ha,_,h₁⟩:=m0p i (h+1)
 obtain⟨b,hb,_,h₂⟩:=m0p i k
 have hm:=fsB i yPeak hy
 have hi:=aAd i
 unfold tail at hu h₁ h₂
 simp only[one_mul] at hu
 simp only[sum_add_distrib, ←mul_sum,sum_const,card_range,smul_eq_mul] at hs
 simp only[sum_add_distrib,sum_const,card_range,smul_eq_mul] at hi
 unfold aqm penalty
 linarith only[hs,hu,h₁,h₂,ha,hb,hm,hi,Nat.zero_le a]
end Scalar
end mZK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace mZK
namespace Scalar
open Finset
open aaa aaa.adI.Mix
/-- The gain plateau, keeping the two supply parameters explicit. -/
def m0k(s b c r t:ℕ):ℕ:=
 let x:=min (3*s) (2*s+r)
 let q:=min x (s+b+min c r)
 let q:=min q ((6*s+3*b)/4)
 let q:=min q ((4*s+2*b+r)/3)
 let q:=min q (s+t)
 min q ((2*s+b+t)/2)
theorem fits(s b c r t p:ℕ):
  p≤ m0k s b c r t↔
    p≤3*s∧p≤2*s+r∧p≤ s+b+c∧p≤ s+b+r ∧
    4*p≤6*s+3*b∧3*p≤4*s+2*b+r∧p≤ s+t∧2*p≤2*s+b+t:=by
 simp only[m0k,le_min_iff]
 omega
theorem m0i(L:Line)(x j p r t:ℕ)(hr:r=min L.e (L.f-j))
  (ht:t=min (L.f-j+r) L.t₀):
  p≤L.aaK x j↔p≤3*x∧p≤2*x+r∧p≤x+t ∧
   p≤ m0k L.s L.b L.c r t:=by
 unfold Line.aaK asd.aQA.m0h asd.bhn asd.aaK asd.limit
 dsimp only
 rw[←hr]
 unfold Line.t₀ at ht
 generalize hm:min (2*L.r) (L.r+min L.e L.c)=m at *
 simp only[fits,le_min_iff]
 omega
theorem level(L:Line){r t u m:ℕ}(hr:r=min L.e L.f)(ht:t=min (L.f+r) L.t₀)
  (hu:u=m0k L.s L.b L.c r t)(hm:u≤ m):L.aaK m 0=u:=by
 have eq:=fun p=>m0i L m 0 p r t (by simpa using hr) (by simpa using ht)
 refine le_antisymm ?_ ((eq u).mpr ⟨by omega,by omega,by omega,hu.le⟩)
 exact((eq _).mp le_rfl).2.2.2.trans hu.ge
structure m0g(s r t u y z v:ℕ):Prop where
 yz:y≤z
 zv:z≤v
 vs:v≤ s
 yr:y≤r
 yzt:y+z≤t
 sum:u=y+z+v
theorem aOu{s b c r t u y z v:ℕ}(hu:u=m0k s b c r t)
  (hy:y=min (min r (t/2)) (u/3))(hz:z=min (t-y) ((u-y)/2))(hv:v=u-y-z):
  m0g s r t u y z v:=by
 obtain⟨h₁,h₂,_,_,_,_,h₃,_⟩:=(fits s b c r t u).mp hu.le
 constructor<;>omega
theorem m0j(L:Line){r t u y z v:ℕ}(hr:r=min L.e L.f)
  (ht:t=min (L.f+r) L.t₀)(hu:u=m0k L.s L.b L.c r t)
  (hs:m0g L.s r t u y z v)(x:ℕ):
  min (min (3*x) (2*x+y)) (min (x+y+z) u)≤L.aaK x 0:=by
 rw[m0i L x 0 _ r t (by simpa using hr) (by simpa using ht)]
 obtain⟨_,_,_,hyr,hyzt,_⟩:=hs
 rw[←hu]
 omega
theorem aef(L:Line){r t u y z v W P Y₀:ℕ}(hr:r=min L.e L.f)
  (ht:t=min (L.f+r) L.t₀)(hu:u=m0k L.s L.b L.c r t)
  (hs:m0g L.s r t u y z v)
  (hW:W=max (y+z) (2*u-(2*L.s+L.b)))
  (hP:P=max (3*u-(4*L.s+2*L.b)) (max ((W+1)/2) (W-L.e)))
  (hY₀:Y₀≤L.f-P):
  u≤L.aaK v Y₀:=by
 by_cases hy:Y₀=0
 · subst Y₀
   refine le_trans ?_ (m0j L hr ht hu hs v)
   obtain⟨hyz,hzv,_,_,_,he⟩:=hs
   omega
 generalize hR:min L.e (L.f-Y₀)=R
 generalize hT:min (L.f-Y₀+R) L.t₀=T
 rw[m0i L v Y₀ _ R T hR.symm hT.symm,fits]
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=(fits _ _ _ _ _ _).mp hu.le
 obtain⟨hyz,hzv,hvs,hyr,hyzt,he⟩:=hs
 clear hu
 obtain⟨hW₁,hW₂,hF₁,hF₂,hF₃⟩:y+z≤W∧2*u≤2*L.s+L.b+W ∧
   W≤2*(L.f-Y₀)∧W≤(L.f-Y₀)+L.e∧3*u≤4*L.s+2*L.b+(L.f-Y₀):=by
  omega
 clear hP hW hY₀
 have hw:W≤L.f-Y₀+R:=by omega
 have hE:2*v+R≥u∧2*L.s+R≥u∧L.s+L.b+R≥u ∧
   4*L.s+2*L.b+R≥3*u:=by
  omega
 obtain⟨_,_,_,_⟩:=hE
 exact⟨by omega,by omega,by omega,h₁,by omega,h₃,by omega,h₅,by omega,by omega,by omega⟩
end Scalar
end mZK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace mZK
namespace Scalar
open Finset
open aaa.adI.Mix
def regular(y z v U h l A C:ℕ):=
  qt y+qt z+qt v+qt (U-h)+2*h*l+qt (l-1-A)+qt (l-1-C)
/-- Two reflected staircases dominate every column, including the corners
where one of the supports is clipped by the finite width. -/
theorem column{a m B y z v U h A C u G:ℕ}(ha:a≤B)(hu:u=y+z+v)
  (hm:m=u+U)(hh:m≤B+y+z+h)(hA:m+A≤2*B+y+h)
  (hC:m+A+C≤3*B+h)
  (hg:min (min (3*Line.agE B a) (2*Line.agE B a+y))
     (min (Line.agE B a+y+z) u)≤G):
  m-(a+G)≤(y-a)+(z-a)+(v-a)+(U-h-a)+h+(a-A)+(a-C):=by
 have hy':y≤y-a+a:=by omega
 have hz':z≤z-a+a:=by omega
 have hv':v≤v-a+a:=by omega
 have hU':U≤U-h-a+h+a:=by omega
 have hA':a≤a-A+A:=by omega
 have hC':a≤a-C+C:=by omega
 have hr:B≤Line.agE B a+a∨a=Line.agE B a:=by unfold Line.agE;omega
 simp only[min_le_iff] at hg
 rw[Nat.sub_le_iff_le_add]
 rcases hr with h₁|h₁<;>rcases hg with (h₂|h₂)|(h₂|h₂) <;>
  linarith only[hu,hm,hh,hA,hC,hy',hz',hv',hU',hA',hC',h₁,h₂,
   Nat.zero_le (y-a),Nat.zero_le (z-a),Nat.zero_le (v-a),Nat.zero_le (U-h-a),
   Nat.zero_le (a-A),Nat.zero_le (a-C)]
theorem base(L:Line){r t u y z v U h l A C B:ℕ}(i:ℕ)(hr:r=min L.e L.f)
  (ht:t=min (L.f+r) L.t₀)(hu:u=m0k L.s L.b L.c r t)
  (hs:m0g L.s r t u y z v)(hm:525=u+U)
  (hB:L.s≤B)(hl:l≤B+1)(hh:h=525-(B+y+z))
  (hA:A=min (2*B+y+h-525) ((3*B+h-525)/2))
  (hC:C=3*B+h-525-A):
  2*(L.sum 525 B l i+L.ap9 525 B l i)≤regular y z v U h l A C:=by
 have ha:525+A≤2*B+y+h∧525+A+C≤3*B+h:=by
  have hy:=hs.yz
  have hv:=hs.zv
  have hv':=hs.vs
  omega
 rw[L.sum_eq 525 i hl,L.m0q, ←sum_add_distrib]
 have hb:(∑a∈range l,(L.agx 525 B a i+L.aln 525 B a i)) ≤
    ∑a∈range l,((y-a)+(z-a)+(v-a)+(U-h-a)+h+(a-A)+(a-C)):=by
  refine sum_le_sum fun a h₀=> ?_
  have h₁:a≤B:=by have:=mem_range.mp h₀;omega
  rw[L.a5c 525 i h₁]
  exact column h₁ hs.sum hm (by omega) ha.1 ha.2
   (m0j L hr ht hu hs (Line.agE B a))
 simp only[sum_add_distrib,sum_const,card_range,smul_eq_mul] at hb
 rw[sum_add_distrib]
 unfold regular
 linarith only[hb,falling l y,falling l z,falling l v,falling l (U-h),
  gxA l A,gxA l C]
end Scalar
end mZK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace mZK
namespace Scalar
open Finset
open aaa.adI.Mix
theorem m0o(L:Line){B u T j z n:ℕ}(hz:z≤n)
  (ht:z=0∨L.test B u T j z):z≤L.trim B u T j n:=by
 induction n with
 | zero=>exact hz
 | succ n ih=>
  rw[Line.trim]
  split
  · exact hz
  rename_i hf
  apply ih
  by_contra! he
  have:z=n+1:=by omega
  subst z
  exact hf (ht.resolve_left (by omega))
/-- Witness for a prefix.  If the two staircases have already met, only
the part of the order that fits into the remaining width is used. -/
theorem witness{U v j B h Y₀:ℕ}(hj:1≤j)(hm:5*j+v≤U)
  (hh:h=U+v-B)(hy:Y₀≤B-(U+v)):
  ∃z,z≤3*j∧z-2*j≤Y₀∧(z=0∨U-5*j+2*z+v≤B) ∧
   4*j+2*min j Y₀+(h+1-5*j)≤2*z+(h+1-j):=by
 by_cases he:h=0
 · refine⟨2*j+min j Y₀,by omega,by omega,Or.inr ?_,by omega⟩
   omega
 · refine⟨min (2*j) ((5*j-h)/2),by omega,by omega,?_,?_⟩<;>omega
theorem m0l(L:Line){B U u v j Y₀ h:ℕ}
  (hj:1≤j)(hm:5*j+v≤U)(hh:h=U+v-B)(hy:Y₀≤B-(U+v))
  (hf:Y₀≤L.f)(h₀:L.aaK 525 0=u)(hu:525=u+U)(ht:u≤L.aaK v Y₀):
  2*(U+1+min j Y₀)+(h+1-5*j)≤2*L.front 525 B j+(h+1-j)+6*j:=by
 obtain⟨z,hz,hz',hz'',he⟩:=witness hj hm hh hy
 have hp:z=0∨L.test B u (U-5*j) j z:=by
  rcases hz'' with h|h
  · exact Or.inl h
  right
  rw[Line.test,decide_eq_true_eq]
  exact⟨by omega,by omega,ht.trans (L.mono (by omega) hz')⟩
 have htr:=m0o L hz hp
 unfold Line.front
 dsimp only
 rw[h₀,if_pos (by omega)]
 rw[show 525-(5*j+u)=U-5*j by omega]
 omega
theorem miJ{U v j B h k l Y₀:ℕ}(hj:1≤j)(hh:h=U+v-B)
  (hy:Y₀≤B-(U+v))(hk:k=U+1-l):
  2*(U+1+min j Y₀)+(h+1-5*j) ≤
   2*l+(h+1-j)+2*(k-5*j)+2*(k-h)+6*j:=by
 by_cases h₁:h<j
 · omega
 have:Y₀=0:=by omega
 by_cases h₂:h<5*j<;>omega
theorem m0m(L:Line){i j B U u v Y₀ h k l fail:ℕ}
  (hj:1≤j)(hji:j≤ i)(hh:h=U+v-B)(hy:Y₀≤B-(U+v))
  (hf:Y₀≤L.f)(h₀:L.aaK 525 0=u)(hu:525=u+U)(ht:u≤L.aaK v Y₀)
  (hk:k=U+1-l)(he:fail=min 1 (5*i+v-U)):
  2*(U+1+min j Y₀)+(h+1-5*j) ≤
   2*min l (L.front 525 B j)+(h+1-j)+2*(k-5*j)+2*(k-h)+6*j+2*526*fail:=by
 by_cases hx:5*j+v≤U
 · have hl:=miJ hj hh hy hk
   have hg:=m0l L hj hx hh hy hf h₀ hu ht
   omega
 · have:fail=1:=by omega
   omega
theorem gWz(L:Line){i B U u v Y₀ h k l fail:ℕ}
  (hi:Y₀≤ i)(hh:h=U+v-B)(hy:Y₀≤B-(U+v))
  (hf:Y₀≤L.f)(h₀:L.aaK 525 0=u)(hu:525=u+U)(ht:u≤L.aaK v Y₀)
  (hk:k=U+1-l)(he:fail=min 1 (5*i+v-U)):
  aqm i h k+10*Y₀+20*i*(U+1+Y₀) ≤
   20*L.ap9 525 B l i+penalty i h k +
   30*i*(i+1)+10*Y₀*Y₀+20*i*(k-h+526*fail):=by
 have hb:(∑j∈range i,min l (L.front 525 B (j+1)))≤L.ap9 525 B l i:=by
  rw[Line.ap9,aaa.adI.loop_eq]
  exact sum_le_sum fun _ _=>Nat.le_add_right _ _
 have hs:=m0n i U Y₀ h k (k-h) fail (fun j=>min l (L.front 525 B j)) hi
  (fun _ hj hji=>m0m L hj hji hh hy hf h₀ hu ht hk he)
 exact hs.trans (by gcongr)
end Scalar
end mZK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace mZK
namespace Scalar
open Finset
open aaa.adI.Mix
theorem total(L:Line){i B l r t u y z v U h A C W P Y₀ k fail:ℕ}
  (hs:L.s+L.b+L.c≤525)(hB:L.s≤B)(hl:l≤B+1)
  (hr:r=min L.e L.f)(ht:t=min (L.f+r) L.t₀)
  (hu:u=m0k L.s L.b L.c r t)
  (hU:U=525-u)(hy:y=min (min r (t/2)) (u/3))
  (hz:z=min (t-y) ((u-y)/2))(hv:v=u-y-z)
  (hh:h=525-(B+y+z))(hA:A=min (2*B+y+h-525) ((3*B+h-525)/2))
  (hC:C=3*B+h-525-A)
  (hW:W=max (y+z) (2*u-(2*L.s+L.b)))
  (hP:P=max (3*u-(4*L.s+2*L.b)) (max ((W+1)/2) (W-L.e)))
  (hY:Y₀=min i (min (L.f-P) (B-(U+v))))
  (hk:k=U+1-l)(he:fail=min 1 (5*i+v-U)):
  20*L.sum 525 B l i+(aqm i h k+10*Y₀+20*i*(U+1+Y₀)) ≤
   10*regular y z v U h l A C+penalty i h k+30*i*(i+1)+10*Y₀*Y₀ +
     20*i*(k-h+526*fail):=by
 have h₀:=aOu hu hy hz hv
 have hm:=((fits _ _ _ _ _ _).mp hu.le).2.2.1.trans hs
 have h₁:525=u+U:=by rw[hU,Nat.add_sub_of_le hm]
 have h₂:h=U+v-B:=by
  have ha:=h₀.sum
  clear *- ha hh h₁
  omega
 obtain⟨hi,hY',hb'⟩:Y₀≤ i∧Y₀≤L.f-P∧Y₀≤B-(U+v):=
  by simpa only[le_min_iff] using hY.le
 have hb:=base L i hr ht hu h₀ h₁ hB hl hh hA hC
 have hg:=aef L hr ht hu h₀ hW hP hY'
 have h₃:=level L hr ht hu hm
 have hp:=gWz L hi h₂ hb' (hY'.trans (Nat.sub_le ..)) h₃ h₁ hg hk he
 clear *- hb hp
 omega
end Scalar
open aaa.adI.Mix
/-- Scaled cost of a single fixed `i,d,c,b` row of the interpolation support. -/
theorem scalar(i d c b:ℕ)(hd:i+d≤102)(hp:i+d+c≤175)
  (hr:2*(i+d)+c≤204)(hw:4*i+3*d+2*c+b≤368):
  20*(aQ9 (368-4*i) (102-i) (175-i) (204-2*i) b c d).sum 525 (889-2*(i+d+c+b))
   (min (703-(i+d+c+b)) (889-2*(i+d+c+b))+1) i+minus i d c b≤plus i d c b:=by
 let n:=len i d c
 let s:=n-1-b
 let g:=i+d+c+b
 let B:=889-2*g
 let l:=min (703-g) B+1
 let e:=102-i-d
 let f:=175-i-d-c
 let r:=Nat.min e f
 let v₀:=204-2*i-2*d-c
 let t:=Nat.min (f+r) (Nat.min (2*v₀) (v₀+Nat.min e c))
 let x:=min (3*s) (2*s+r)
 let q:=min x (n-1+Nat.min c r)
 let q:=min q ((6*s+3*b)/4)
 let q:=min q ((4*s+2*b+r)/3)
 let q:=min q (s+t)
 let u:=min q ((2*s+b+t)/2)
 let U:=525-u
 let y:=min (Nat.min r (t/2)) (u/3)
 let z:=min (t-y) ((u-y)/2)
 let v:=u-y-z
 let h:=525-(B+y+z)
 let A:=min (2*B+y+h-525) ((3*B+h-525)/2)
 let C:=3*B+h-525-A
 let W:=max (y+z) (2*u-(2*s+b))
 let P:=max (3*u-(4*s+2*b)) (max ((W+1)/2) (W-e))
 let Y₀:=min i (min (f-P) (B-(U+v)))
 let k:=U+1-l
 let fail:=min 1 (5*i+v-U)
 let L:Line:=⟨b,c,s,e,f,v₀⟩
 have hL:aQ9 (368-4*i) (102-i) (175-i) (204-2*i) b c d=L:=by
  dsimp only[aQ9,L,s,n,len,e,f,v₀]
  congr 1<;>omega
 have hs:s+b=n-1:=by unfold s n len;omega
 have hu:u=Scalar.m0k s b c r t:=by
  unfold Scalar.m0k
  rw[hs]
 have hb:s+b+c≤525∧s≤B∧l≤B+1:=by
  unfold l B g s n len
  omega
 rw[hL]
 exact Scalar.total L (i:=i) (B:=B) (l:=l) (r:=r) (t:=t) (u:=u)
  (U:=U) (y:=y) (z:=z) (v:=v) (h:=h) (A:=A) (C:=C) (W:=W) (P:=P)
  (Y₀:=Y₀) (k:=k) (fail:=fail)
  hb.1 hb.2.1 hb.2.2 rfl rfl hu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
end mZK
end
end
end
section
open Finset
noncomputable section
namespace aaa.adI.Mix.m5r.Fast
open Raw aae
local infixl:65 " +% " => Nat.add
local infixl:65 " -% " => Nat.sub
local infixl:70 " *% " => Nat.mul
local infixl:70 " /% " => Nat.div
def low(x y:ℕ):=x -% (x -% y)
def high(x y:ℕ):=y +% (x -% y)
def dWr(b c s e:ℕ):=
 low (low (low (3 *% s) (2 *% s +% e)) (low (s +% b +% c) (s +% b +% e)))
  (low ((6 *% s +% 3 *% b) /% 4) ((4 *% s +% 2 *% b +% e) /% 3))
def m5x(x b c s e f t:ℕ):=
 let r:=low e f
 low (low (low (low (3 *% x) (2 *% x +% r)) (dWr b c s r))
  (low (low (x +% f +% r) (s +% f +% r)) ((2 *% s +% b +% f +% r) /% 2)))
  (low (x +% t) (low (s +% t) (s +% (b +% t) /% 2)))
def step(m s n:ℕ):=
 let j:=low n (m /% s +% 1)
 (2 *% j *% m -% j *% (j -% 1) *% s) /% 2
def m5w(m n r f u:ℕ):=
 let l:=low n (low r (u /% 3) +% 1)
 let h:=low n (high l (low f ((u -% r) /% 2) +% 1))
 let j:=low n (high h (u -% (f +% r) +% 1))
 step m 4 l +% step (m -% r -% 3 *% l) 3 (h -% l) +%
 step (m -% (f +% r) -% 2 *% h) 2 (j -% h) +% step (m -% u -% j) 1 (n -% j)
def m5v(m z n r f u:ℕ):=
 let l:=low n (low r (u /% 3) +% 1)
 let h:=low n (high l (low f ((u -% r) /% 2) +% 1))
 let j:=low n (high h (u -% (f +% r) +% 1))
 step (m -% z) 2 l +% step (m -% z -% r -% l) 1 (h -% l) +%
  (j -% h) *% (m -% z -% (f +% r)) +% step (m +% n -% 1 -% z -% u) 1 (n -% j)
def test(b c s e f t B u a g z:ℕ):Bool:=
 let q:=z -% 2 *% g
 let r:=a +% 2 *% z
 Nat.ble r B && Nat.ble q f && Nat.ble u (m5x (low a (B -% r)) b c s e (f -% q) t)
def cut(b c s e f t B u a g:ℕ):ℕ→ℕ
 | 0=>0
 | j+1=>if test b c s e f t B u a g (j+1) then j+1 else cut b c s e f t B u a g j
def front(b c s e f t m B u g:ℕ):=
 if Nat.ble (5 *% g +% u) m then
  let a:=m -% (5 *% g +% u)
  a +% 1 +% cut b c s e f t B u a g (3 *% g)
 else 0
def ap9(b c s e f t m B n i:ℕ):=
 let u:=m5x m b c s e f t
 loop (fun j=>
   let z:=front b c s e f t m B u (j +% 1)
   low n z +% (n -% high z ((3 *% B +% 5 *% (j +% 1) +% 1 -% m) /% 2))) i
def rate(b c s e f v m B n i:ℕ):=
 let x:=low n (B /% 2 +% 1)
 let y:=B +% 1 -% x
 let t:=low (2 *% v) (v +% low e c)
 let w:=low e f
 let r:=low w (low (f +% w) t /% 2)
 let j:=low (f +% w) t -% r
 let u:=low (low (dWr b c s w) (low (s +% f +% w) ((2 *% s +% b +% f +% w) /% 2)))
      (low (s +% t) (s +% (b +% t) /% 2))
 m5w m x r j u +% (m5v m B y r j u -% m5v m B (y -% (n -% x)) r j u) -%
  ap9 b c s e f t m B n i
def are:ℕ:=1000000000000000
def d4m(T:m5r)(i d:ℕ):=
 let w:=T.W -% 4 *% i -% 3 *% d
 let s:=i +% d
 if Nat.ble d (T.H -% i) then
  loop (fun c=>
   if Nat.ble (s +% c) T.P && Nat.ble (2 *% s +% c) T.R then
    let l:=w -% 2 *% c
    loop (fun b=>
     let g:=s +% c +% b
     let n:=low (T.D +% 1 -% g) (T.K +% 1 -% 2 *% g)
     step (T.M *% 178276 -% (T.depth -% 1) *% 46109 -% g *% 132167) 132167 n +%
      are *% rate b c (l -% b) (low T.H (T.R /% 2) -% s) (T.P -% (s +% c))
      (T.R -% (2 *% s +% c)) T.M (T.K -% 2 *% g)
      n i) (l +% 1)
   else 0) (w /% 2 +% 1)
 else 0
def axa(T:m5r)(i:ℕ):=loop (d4m T i) ((T.W -% 4 *% i) /% 3 +% 1)
def total(T:m5r):=loop (axa T) (T.N +% 1)
def rowSpan(T:m5r):=T.W /% 3 +% 1
def entry(T:m5r)(j:ℕ):=
 let i:=j /% rowSpan T
 let d:=Nat.mod j (rowSpan T)
 if Nat.ble d ((T.W -% 4 *% i) /% 3) then d4m T i d else 0
def run(T:m5r)(s n:ℕ):=loop (fun j=>entry T (s +% j)) n
end aaa.adI.Mix.m5r.Fast
end
end
