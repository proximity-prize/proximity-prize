import ProximityPrize.SubmissionLower.AffineRadical
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
def adb(δ L:Derivation ℤ Φ Φ):Derivation ℤ Φ Φ where
 toLinearMap:=δ.toLinearMap.comp L.toLinearMap-L.toLinearMap.comp δ.toLinearMap
 map_one_eq_zero':=by change δ (L 1)-L (δ 1)=0;simp
 leibniz' x y:=by
  change δ (L (x*y))-L (δ (x*y))=x*(δ (L y)-L (δ y))+y*(δ (L x)-L (δ x))
  simp only[Derivation.leibniz,smul_eq_mul,map_add]
  ring
theorem ade(δ L:Derivation ℤ Φ Φ)(x:Φ):
  adb δ L x=δ (L x)-L (δ x):=rfl
def abX(δ:Derivation ℤ Φ Φ)(n:ℕ)(x:Φ):=δ^[n+1] x=0
theorem abX.zero(δ:Derivation ℤ Φ Φ)(n:ℕ):abX δ n 0:=by
 induction n with
 | zero=>exact map_zero δ
 | succ n ih=>unfold abX at *;rw[Function.iterate_succ_apply',ih,map_zero]
theorem abX.up(h:abX δ n x)(h':n≤ m):abX δ m x:=by
 induction m,h' using Nat.le_induction with
 | base=>exact h
 | succ m h ih=>unfold abX at *;rw[Function.iterate_succ_apply',ih,map_zero]
theorem abX.step:abX δ (n+1) x↔abX δ n (δ x):=
 by unfold abX;rw[Function.iterate_succ_apply]
theorem abX.add(h:abX δ n x)(h':abX δ n y):abX δ n (x+y):=by
 induction n generalizing x y with
 | zero=>exact(map_add δ x y).trans (by rw[show δ x=0 from h,show δ y=0 from h',zero_add])
 | succ n ih=>
  rw[step,map_add]
  exact ih (step.mp h) (step.mp h')
theorem abX.sub(h:abX δ n x)(h':abX δ n y):abX δ n (x-y):=by
 induction n generalizing x y with
 | zero=>exact(map_sub δ x y).trans (by rw[show δ x=0 from h,show δ y=0 from h',sub_zero])
 | succ n ih=>
  rw[step,map_sub]
  exact ih (step.mp h) (step.mp h')
namespace abX
theorem mul{n m:ℕ}{x y:Φ}(h:abX δ n x)(h':abX δ m y):abX δ (n+m) (x*y):=by
 cases n with
 | zero=>
  rw[zero_add]
  have hx:δ x=0:=h
  induction m generalizing y with
  | zero=>
   change δ (x*y)=0
   rw[δ.leibniz,hx,show δ y=0 from h',smul_zero,smul_zero,add_zero]
  | succ m ih=>
   rw[step,δ.leibniz,hx,smul_zero,add_zero,smul_eq_mul]
   exact ih (step.mp h')
 | succ n=>
  rw[Nat.succ_add,step,δ.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
  refine abX.add ?_ (mul (step.mp h) h')
  cases m with
  | zero=>rw[show δ y=0 from h',mul_zero];exact abX.zero ..
  | succ m=>
   rw[show n+(m+1)=n+1+m by omega]
   exact mul h (step.mp h')
termination_by n+m
decreasing_by all_goals omega
end abX
theorem abX.left(h:abX δ 0 y)(h':abX δ n x):abX δ n (y*x):=by
 simpa only[zero_add] using h.mul h'
namespace abX
theorem bracket{n:ℕ}{x:Φ}(h:abX δ n x)
  (hc:∀i:ℕ,adb δ (adb δ L) (δ^[i] x)=0):
  abX δ (n+1) (L x):=by
 have hh:abX δ n (adb δ L x):=by
  have hu (j:ℕ):δ^[j] (adb δ L x)=adb δ L (δ^[j] x):=by
   induction j with
   | zero=>rfl
   | succ j ih=>
    rw[Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact sub_eq_zero.mp (hc j)
  unfold abX at *
  rw[hu,h,map_zero]
 rw[step,show δ (L x)=adb δ L x+L (δ x) by rw[ade,sub_add_cancel]]
 apply hh.add
 cases n with
 | zero=>rw[show δ x=0 from h,map_zero];exact abX.zero ..
 | succ n=>
  apply bracket (step.mp h)
  intro i
  rw[←Function.iterate_succ_apply]
  exact hc _
termination_by n
decreasing_by omega
end abX
set_option backward.isDefEq.respectTransparency false
def adh(H:MvPolynomial Coord E):
  Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E):=
 pderiv 3 H•(pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ-pderiv 1 H•(pderiv (R:=E) (σ:=Coord) 3).restrictScalars ℤ
theorem adi(H P:MvPolynomial Coord E):
  adh H P=pderiv 3 H*pderiv 1 P-pderiv 1 H*pderiv 3 P:=rfl
theorem adk(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0):∃δ,Partial φ 1 δ ∧
   ∀P,active P 2→δ (φ P)=φ (pderiv 1 P):=by
 have ht:Tangent (adh H) (RingHom.ker φ.toRingHom):=by
  rw[adm hp]
  apply Tangent.principal
  rw[adi,mul_comm,sub_self]
  exact Ideal.zero_mem _
 obtain⟨D,hD⟩:=hφ.extend ht
 let z:=φ (pderiv 3 H)
 have he (P:MvPolynomial Coord E):
   (z⁻¹•D) (φ P)=z⁻¹*φ (adh H P):=congrArg (z⁻¹ * ·) (hD P)
 refine⟨z⁻¹•D,⟨?_,?_,?_⟩,?_⟩
 · intro c
   rw[←φ.commutes,he,adi]
   change z⁻¹*φ (pderiv 3 H*pderiv 1 (C c)-pderiv 1 H*pderiv 3 (C c))=0
   simp
 · rw[axis,he,adi]
   simpa[pderiv_X,z] using inv_mul_cancel₀ hn
 · intro i hi
   obtain⟨hi,hj⟩:=hi
   rw[axis,he,adi]
   simp[pderiv_X,hi,hj]
 intro P hu
 rw[he,adi,hu.silent (show(2:Coord)<3 by decide),mul_zero,sub_zero,map_mul,←mul_assoc,
  inv_mul_cancel₀ hn,one_mul]
def adr(φ:MvPolynomial Coord E →ₐ[E] Φ)(D₀ δ:Derivation ℤ Φ Φ):=
 D₀-axis φ 2•δ
theorem ads(φ:MvPolynomial Coord E →ₐ[E] Φ)(D₀ δ:Derivation ℤ Φ Φ)(x:Φ):
  adr φ D₀ δ x=D₀ x-axis φ 2*δ x:=rfl
theorem adw(D₁:Derivation ℤ Φ Φ)
  (h₀:∀a:E,D₁ (algebraMap E Φ a)∈Plane.base φ 2)
  (h₁:D₁ (axis φ 0)∈Plane.base φ 2)(h₂:D₁ (axis φ 1)∈Plane.base φ 2)
  (hx:x∈Plane.base φ 2):D₁ x∈Plane.base φ 2:=by
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>D₁ x∈Plane.base φ 2)
  ?_ h₀ ?_ ?_ ?_ hx
 · rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
   rcases (show i=0∨i=1 by omega) with rfl|rfl<;>assumption
 · intro a b _ _ ha hb;rw[map_add];exact add_mem ha hb
 · intro a ha hu;rw[D₁.leibniz_inv,smul_eq_mul]
   exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hu
 intro a b ha hb hu hv
 rw[D₁.leibniz,smul_eq_mul,smul_eq_mul]
 exact add_mem (mul_mem ha hv) (mul_mem hb hu)
theorem Partial.adl(h:Partial φ 1 δ)(hx:x∈Plane.base φ 2):δ x∈Plane.base φ 2:=
 adw δ (fun a=>by rw[h.quiet a];exact zero_mem _)
  (by rw[h.adu 0 ⟨by decide,by decide⟩];exact zero_mem _) (by rw[h.own];exact one_mem _) hx
theorem Flow.adt (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ) (hx : x ∈ Plane.base φ 2) :
    adr φ D₀ δ x ∈ Plane.base φ 2 :=
  adw (adr φ D₀ δ) (fun a => by rw [ads,hf.start,h.quiet a,mul_zero,sub_zero];exact (Plane.base φ 2).algebraMap_mem _)
    (by rw [ads,h.adu 0 ⟨by decide,by decide⟩,hf.next 0 Dp,mul_zero,sub_zero]
        exact acU φ (j:=1) ⟨by decide,by decide⟩)
    (by rw [ads,h.own,hf.next 1 Dp,mul_one];change axis φ 2 - axis φ 2 ∈ Plane.base φ 2; rw [sub_self];exact zero_mem _) hx
theorem Flow.adp(hf:Flow φ d₀ D₀)(h:Partial φ 1 δ):
  ac9 (Plane.base φ 2) (adb δ (adb δ (adr φ D₀ δ))):=by
 have hh:ac9 E (adb δ (adb δ (adr φ D₀ δ))):=by
  intro a
  have hv:∀a:E,δ (algebraMap E Φ a)=0:=h.quiet
  simp only[ade,ads,hv,hf.start,map_zero,mul_zero,sub_zero]
 apply hh.adjoin
 rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
 have h₀:D₀ (axis φ 0)=axis φ 1:=hf.next _ Dp
 have h₁:D₀ (axis φ 1)=axis φ 2:=hf.next _ Dp
 rcases (show i=0∨i=1 by omega) with rfl|rfl <;>
  simp only[ade,ads,h.adu 0 ⟨by decide,by decide⟩,h.own,h₀,h₁,Derivation.map_one_eq_zero,map_zero,mul_one,mul_zero,sub_zero,sub_self]
theorem Flow.ada(hf:Flow φ d₀ D₀)(h:Partial φ 1 δ)(hx:x∈Plane.base φ 2)
  (hd:abX δ n x):abX δ (n+1) (adr φ D₀ δ x):=by
 apply abX.bracket hd
 intro i
 have hi:δ^[i] x∈Plane.base φ 2:=by
  induction i with
  | zero=>exact hx
  | succ i ih=>rw[Function.iterate_succ_apply'];exact h.adl ih
 exact hf.adp h ⟨_,hi⟩
end aaa.Plane
end
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
theorem ado(ht:Transcendental (base φ 2) z)
  (hx:x∉floorRing φ)(hz:D₀ z=0)
  (hs:x∈IntermediateField.adjoin (base φ 2) {z})
  (hg:z∈IntermediateField.adjoin (base φ 2) {x}):
  ∃Z₁ u v:Φ,Z₁∈base φ 2∧u∈base φ 2∧v∈base φ 2∧u≠0 ∧
   D₀ Z₁*(x+u*v)^2+D₀ u*x-u*D₀ x-u^2*D₀ v=0:=by
 let K:=base φ 2
 obtain⟨a,b,c,d,he,hn⟩:=abU ht hs hg
 have hnz:z≠0:=by
  intro h
  exact ht (by rw[h];exact isAlgebraic_zero)
 have gen:∃w A B C' D':Φ,D₀ w=0∧w∉K∧A∈K∧B∈K∧C'∈K∧D'∈K∧C'≠0 ∧
   x*(C'*w+D')=A*w+B:=by
  have hz':z∉K:=fun h=>
   ht (show IsAlgebraic K (algebraMap K Φ ⟨z,h⟩) from isIntegral_algebraMap.isAlgebraic)
  change x*((c:Φ)*z+(d:Φ))=(a:Φ)*z+(b:Φ) at he
  change (c:Φ)*z+(d:Φ)≠0 at hn
  by_cases hc:(c:Φ)=0
  · have hd:(d:Φ)≠0:=by simpa[hc] using hn
    refine⟨z⁻¹,b,a,d,c,by rw[D₀.leibniz_inv,hz,smul_zero],?_,
     b.property,a.property,d.property,c.property,hd,?_⟩
    · intro hv;exact hz' (by simpa only[inv_inv] using inv_mem hv)
    apply mul_right_cancel₀ hnz
    simp only[mul_assoc,add_mul,inv_mul_cancel₀ hnz,mul_one]
    linear_combination he
  exact⟨z,a,b,c,d,hz,hz',a.property,b.property,c.property,d.property,hc,he⟩
 obtain⟨w,A,B,C',D',h₁,h₂,ha,hb,hc,hd,hn,h⟩:=gen
 let Z₁:= -D'/C'
 let Y₁:= -A/C'
 let u:=B/C'+Y₁*D'/C'
 have hs:Z₁∈K:=div_mem (neg_mem hd) hc
 have ht:Y₁∈K:=div_mem (neg_mem ha) hc
 have hi:u∈K:=by
  unfold u
  exact add_mem (div_mem hb hc) (div_mem (mul_mem ht hd) hc)
 have hm:(w-Z₁)*(x+Y₁)=u:=by
  unfold Z₁ u Y₁
  field_simp
  linear_combination C'*h
 have hj:u≠0:=by
  rw[←hm];refine mul_ne_zero (sub_ne_zero.mpr (fun he=>h₂ (he.symm ▸ hs))) ?_
  intro h
  exact hx (floor_base (show x∈K by rw[eq_neg_of_add_eq_zero_left h];exact neg_mem ht))
 refine⟨Z₁,u,Y₁/u,hs,hi,div_mem ht hi,hj,?_⟩
 have hs':u*(Y₁/u)=Y₁:=by field_simp
 have hv:=congrArg D₀ hm
 rw[←hs'] at hm hv
 rw[D₀.leibniz,map_sub,h₁,zero_sub,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
  smul_eq_mul,smul_eq_mul] at hv
 linear_combination -(x+u*(Y₁/u))*hv+(D₀ x+D₀ u*(Y₁/u)+u*D₀ (Y₁/u))*hm
theorem adg(hp:aab.principal φ H)(hd:H.degreeOf 3=2)
  (hg:G.degreeOf 3=1)(hx:x∈floorRing φ)(hy:y∈floorRing φ)
  (he:x*φ G+y=0):x=0∧y=0:=by
 suffices hh:x=0 by rw[hh,zero_mul,zero_add] at he;exact⟨hh,he⟩
 by_contra hn
 obtain⟨P,Q,hp₀,hq₀,hq,hv⟩:=acV hx
 obtain⟨U,V,hu₀,hv₀,hv',hy'⟩:=acV hy
 have hp':P≠0:=fun h=>(mul_ne_zero hn hq) (by rw[←hv,h,map_zero])
 have hvn:V≠0:=fun h=>hv' (by rw[h,map_zero])
 have hh:H∣(P*V)*G+U*Q:=by
  refine(hp _).mp ?_
  simp only[map_add,map_mul,hv,hy']
  linear_combination φ V*φ Q*he
 have h₁:=Graph.ac2 (acg hp₀ (hv₀.weaken Dp))
 have h₂:=Graph.ac2 (acg hu₀ (hq₀.weaken Dp))
 have hg':G≠0:=by intro h;simp[h] at hg
 have h₃:(P*V*G).degreeOf 3=1:=by rw[degreeOf_mul_eq (mul_ne_zero hp' hvn) hg',h₁,hg]
 obtain⟨R,hR⟩:=hh
 have hr:H*R≠0:=by
  intro hz
  rw[hz] at hR
  have hu:=eq_neg_of_add_eq_zero_left hR
  rw[hu,degreeOf_neg,h₂] at h₃
  contradiction
 have h₄:=degreeOf_add_le 3 (P*V*G) (U*Q)
 rw[hR,degreeOf_mul_eq (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),h₃,h₂,hd] at h₄
 omega
theorem adq(ht:Transcendental (base φ 2) (axis φ 2))
  (hx:x∈base φ 2)(hy:y∈base φ 2)(hz:z∈base φ 2)
  (he:x*axis φ 2^2+y*axis φ 2+z=0):x=0∧y=0∧z=0:=by
 let a:base φ 2:=⟨x,hx⟩
 let b:base φ 2:=⟨y,hy⟩
 let c:base φ 2:=⟨z,hz⟩
 let f:=Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c
 have h:f=0:=by
  apply transcendental_iff_injective.mp ht
  simp only[f,map_zero,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
  exact he
 have h₂:a=0:=by simpa[f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p:Polynomial (base φ 2)=>p.coeff 2) h
 have h₁:b=0:=by simpa[f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p:Polynomial (base φ 2)=>p.coeff 1) h
 have h₀:c=0:=by simpa[f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p:Polynomial (base φ 2)=>p.coeff 0) h
 exact⟨congrArg Subtype.val h₂,congrArg Subtype.val h₁,congrArg Subtype.val h₀⟩
theorem adf[CharP Φ 2130706433]
  (hp:aab.principal φ H)(hd:H.degreeOf 3=2)
  (hg:G.degreeOf 3=1)(ht:Transcendental (base φ 2) (axis φ 2))
  (hf:Flow φ d₀ D₀)(h:Partial φ 1 δ)
  (ha:α₀∈base φ 2)(hb:β₀∈base φ 2)(hc:γ₀∈base φ 2)
  (hh:G₁∈base φ 2)(hh':G₂∈base φ 2)
  (hZ:Z₀∈base φ 2)(hu:u₀∈base φ 2)(hv:v₀∈base φ 2)
  (hn:u₀≠0)(ha':α₀≠0)(hd':G₁≠0)
  (h₁:(φ G)^2=G₂+axis φ 2*G₁)
  (h₂:φ G=α₀*D₀ (axis φ 2)+(β₀+axis φ 2*γ₀))
  (h₃:D₀ Z₀*(φ G+u₀*v₀)^2+D₀ u₀*φ G-u₀*D₀ (φ G)-u₀^2*D₀ v₀=0):
  let M:=adr φ D₀ δ
  δ Z₀=0∧2*G₁*δ u₀=u₀*δ G₁∧u₀^2*δ v₀=M Z₀*G₁ ∧
  2*α₀*(M Z₀*(G₂+u₀^2*v₀^2)-u₀^2*M v₀)=u₀*G₁:=by
 let M:=adr φ D₀ δ
 let s:=axis φ 2
 let x:=φ G
 let p₂:=2*α₀*(δ Z₀*G₁)
 let p₁:=2*α₀*(M Z₀*G₁+δ Z₀*(G₂+u₀^2*v₀^2)-u₀^2*δ v₀)
 let p₀:=2*α₀*(M Z₀*(G₂+u₀^2*v₀^2)-u₀^2*M v₀)-u₀*G₁
 let t₁:=2*u₀*v₀*δ Z₀+δ u₀
 let t₀:=2*u₀*v₀*M Z₀+M u₀
 let q₂:=2*α₀*G₁*t₁-u₀*α₀*δ G₁
 let q₁:=2*α₀*(G₁*t₀+G₂*t₁)-u₀*α₀*(M G₁+δ G₂)+u₀*G₁*γ₀
 let q₀:=2*α₀*G₂*t₀-u₀*α₀*M G₂+u₀*G₁*β₀
 have hP:(p₂* s^2+p₁*s+p₀)*x+(q₂*s^2+q₁*s+q₀)=0:=by
  have hh₁:=congrArg D₀ h₁
  rw[sq,D₀.leibniz,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh₁
  dsimp only[p₂,p₁,p₀,q₂,q₁,q₀,t₁,t₀,x,M,ads,s]
  linear_combination 2*α₀*(φ G)*h₃+u₀*α₀*hh₁-u₀*G₁*h₂ -
   2*α₀*(D₀ Z₀*(φ G+2*u₀*v₀)+D₀ u₀)*h₁
 have hs:s∈floorRing φ:=acG φ Dp
 have he:(2:Φ)∈base φ 2:=by simpa using (base φ 2).natCast_mem 2
 have hu':∀a∈base φ 2,M a∈base φ 2:=fun _ h'=>hf.adt h h'
 have hv':∀a∈base φ 2,δ a∈base φ 2:=fun _ h'=>h.adl h'
 have h₀:p₂∈base φ 2∧p₁∈base φ 2∧p₀∈base φ 2∧q₂∈base φ 2 ∧
   q₁∈base φ 2∧q₀∈base φ 2:=by
  dsimp only[p₂,p₁,p₀,q₂,q₁,q₀,t₀,t₁]
  repeat' first | assumption | apply hu' | apply hv' | apply And.intro | apply add_mem | apply sub_mem | apply mul_mem |
   apply pow_mem
 obtain⟨hp₂,hp₁,hp₀,hq₂,hq₁,hq₀⟩:=h₀
 have hi {a b c:Φ} (a':a∈base φ 2) (b':b∈base φ 2) (c':c∈base φ 2):
   a*s^2+b*s+c∈floorRing φ:=
  add_mem (add_mem (mul_mem (floor_base a') (pow_mem hs 2)) (mul_mem (floor_base b') hs))
   (floor_base c')
 obtain⟨hP,hQ⟩:=adg hp hd hg (hi hp₂ hp₁ hp₀) (hi hq₂ hq₁ hq₀) hP
 obtain⟨hA,hB,hC⟩:=adq ht hp₂ hp₁ hp₀ hP
 have hD:=(adq ht hq₂ hq₁ hq₀ hQ).1
 have htwo:(2:Φ)≠0:=by
  simpa only[Nat.cast_ofNat] using (show(↑(2:ℕ):Φ)≠0 by
   rw[Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide)
 have hZ':=(mul_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left (mul_ne_zero htwo ha'))).resolve_right hd'
 refine⟨hZ',?_,?_,sub_eq_zero.mp hC⟩
 · apply mul_left_cancel₀ ha'
   dsimp only[q₂,t₁] at hD
   rw[hZ'] at hD
   linear_combination hD
 dsimp only[p₁] at hB
 rw[hZ',zero_mul,add_zero] at hB
 exact(sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left (mul_ne_zero htwo ha'))).symm
end aaa.Plane
end
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
theorem adv(hf:Flow φ d₀ D₀)(h:Partial φ 1 δ)
  (hZ:Z₀∈base φ 2)(hv:v₀∈base φ 2)
  (hn:u₀≠0)(hd':G₁≠0)
  (ha:δ α₀=0)(hg₁:abX δ 4 G₁)(hg₂:abX δ 6 G₂)
  (h₁:δ Z₀=0)(h₂:2*G₁*δ u₀=u₀*δ G₁)
  (h₃:u₀^2*δ v₀=adr φ D₀ δ Z₀*G₁)
  (h₄:2*α₀*(adr φ D₀ δ Z₀*(G₂+u₀^2*v₀^2)-u₀^2*adr φ D₀ δ v₀)=u₀*G₁):
  abX δ 9 (u₀*G₁):=by
 let M:=adr φ D₀ δ
 have he:δ (u₀^2/G₁)=0:=by
  rw[δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,sq u₀,δ.leibniz,smul_eq_mul]
  suffices h:G₁*(u₀*δ u₀+u₀*δ u₀)-u₀*u₀*δ G₁=0 by rw[h,mul_zero]
  linear_combination u₀*h₂
 have hi:abX δ 4 (u₀^2):=by
  have hh:=abX.left (show abX δ 0 (u₀^2/G₁) from he) hg₁
  rwa[div_mul_cancel₀ _ hd'] at hh
 have hz:abX δ 1 (M Z₀):=hf.ada h hZ (n:=0) h₁
 have ht:abX δ 2 v₀:=by
  rw[abX.step]
  have hb:abX δ 0 (u₀^2/G₁)⁻¹:=by
   change δ ((u₀^2/G₁)⁻¹)=0
   rw[δ.leibniz_inv,he,smul_zero]
  have he':(u₀^2/G₁)⁻¹*M Z₀=δ v₀:=by
   rw[inv_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hn),mul_comm G₁,←h₃,mul_comm]
  rw[←he'];exact hb.left hz
 have hu:abX δ 3 (M v₀):=hf.ada h hv ht
 have hr:abX δ 0 (2*α₀):=by
  change δ (2*α₀)=0
  rw[δ.leibniz,ha,smul_zero,show(2:Φ)=1+1 by norm_num,map_add];simp
 rw[←h₄]
 have hx:abX δ 8 (G₂+u₀^2*v₀^2):=(hg₂.up Dp).add (hi.mul (show abX δ 4 (v₀^2) by rw[sq];exact ht.mul ht))
 exact hr.left ((hz.mul hx).sub ((hi.mul hu).up Dp))
def abY(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ):=
 ∀R,active R 2→δ (φ R)=φ (pderiv 1 R)
theorem acd(hp:active P 2)(ι:Coord):active (pderiv ι P) 2:=by
 intro i hi
 apply hp i
 exact mem_vars_iff_degreeOf_ne_zero.mpr fun he=>
  (mem_vars_iff_degreeOf_ne_zero.mp hi)
   (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ι i P).trans_eq he))
theorem adx(h:abY φ δ)(hp:active P 2)(hd:P.degreeOf 1≤n):
  abX δ n (φ P):=by
 induction n generalizing P with
 | zero=>
  change δ (φ P)=0
  rw[h _ hp,pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd),map_zero]
 | succ n ih=>
  rw[abX.step,h _ hp]
  exact ih (acd hp 1) ((degreeOf_pderiv_le_sub_one ..).trans (by omega))
def ach:ℕ→ℤ
 | 0=>1
 | n+1=>(3-2*n)*ach n
theorem acp(h:abY φ δ)(hp:active P 2)
  (hy:2*φ P *δ y=3*δ (φ P)*y)(n:ℕ):
  ∃R:MvPolynomial Coord E,active R 2 ∧
   (2*φ P)^n*δ^[n] y=φ R*y ∧
   P∣R-C (ach n:E)*(pderiv 1 P)^n:=by
 induction n with
 | zero=>exact⟨1,aca.mp abo.one,by simp,by simp[ach]⟩
 | succ n ih=>
  obtain⟨R,hr,he,hdiv⟩:=ih
  let B:=C (3-2*(n:E))*pderiv 1 P
  refine⟨B*R+C 2*P*pderiv 1 R,?_,?_,?_⟩
  · have hB:active B 2:=acg (aca.mp (abo.const _)) (acd hp 1)
    exact aca.mp ((aca.mpr (acg hB hr)).add (aca.mpr
     (acg (acg (aca.mp (abo.const _)) hp) (acd hr 1))))
  · have h₀:(2*φ P)*δ ((2*φ P)^n)=n*(2*φ P)^n*(2*δ (φ P)):=by
     cases n with
     | zero=>simp
     | succ k=>
      rw[δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
      simp only[show δ 2=0 by rw[show(2:Φ)=1+1 by norm_num,map_add];simp,mul_zero,add_zero]
      rw[pow_succ];ring
    have hh:=congrArg δ he
    rw[δ.leibniz,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h _ hr] at hh
    rw[Function.iterate_succ_apply',pow_succ,map_add,map_mul φ B R,
     show φ B=(3-2*(n:Φ))*δ (φ P) by
      unfold B
      rw[map_mul,h _ hp,←algebraMap_eq,φ.commutes];simp[map_ofNat]]
    rw[map_mul φ (C 2*P),map_mul φ (C 2),show φ (C 2)=2 by rw[←algebraMap_eq,φ.commutes];simp[map_ofNat]]
    linear_combination 2*φ P*hh-δ^[n] y*h₀-n*(2*δ (φ P))*he+φ R*hy
  · have he':B*R+C 2*P*pderiv 1 R-C (ach (n+1):E)*(pderiv 1 P)^(n+1) =
      B*(R-C (ach n:E)*(pderiv 1 P)^n)+C 2*P*pderiv 1 R:=by
     unfold B
     rw[ach,Int.cast_mul,map_mul,pow_succ]
     push_cast
     ring
    rw[he']
    exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
theorem aci[CharP E 2130706433]
  (hp:aab.principal φ H)(hH:φ (pderiv 3 H)≠0)(h:abY φ δ)
  (hu:active P 2)(hy:2*φ P *δ y=3*δ (φ P)*y)(hn:y≠0)(hd:abX δ 9 y):
  P∣(pderiv 1 P)^10:=by
 obtain⟨R,hr,he,hdiv⟩:=acp h hu hy 10
 have hh:φ R=0:=by
  have hz:δ^[10] y=0:=hd
  rw[hz,mul_zero] at he
  exact(mul_eq_zero.mp he.symm).resolve_right hn
 have hc:(ach 10:E)≠0:=by
  rw[show ach 10=(6081075:ℕ) by decide,Int.cast_natCast,Ne,CharP.cast_eq_zero_iff E 2130706433]
  decide
 have hi:IsUnit (C (ach 10:E):MvPolynomial Coord E):=(isUnit_iff_ne_zero.mpr hc).map C
 have he':R=0:=by by_contra hf;exact acb hp hH hr hf hh
 rw[he',zero_sub,dvd_neg] at hdiv
 exact hi.dvd_mul_left.mp hdiv
theorem Flow.adn[CharP Φ 2130706433][CharP E 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pderiv 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hall:z∈IntermediateField.adjoin (base φ 2) {φ G})
  (ha:active A₀ 0)(hb:β₀∈base φ 2)(hc:γ₀∈base φ 2)
  (hh:active P 1)(hh':active Q 1)
  (ha':φ A₀≠0)(hd':φ P≠0)
  (hl:P.degreeOf 1≤4)(hq:Q.degreeOf 1≤6)
  (h₁:(φ G)^2=φ Q+axis φ 2*φ P)
  (h₂:φ G=φ A₀*D₀ (axis φ 2)+(β₀+axis φ 2*γ₀)):
  P∣(pderiv 1 P)^10:=by
 obtain⟨δ,h,hδ⟩:=adk hp hφ hH
 obtain⟨Z₀,u₀,v₀,hZ,hu,hv,hn,he⟩:=ado ht (abJ hp hd hg) hz
  (hf.generated hφ hz hs (φ G)) hall
 have hx:Transcendental (base φ 2) (axis φ 2):=acT (independent hp hH) 2
 obtain⟨h₀,h₁',h₂',h₃'⟩:=adf hp hd hg hx hf h (ac6 φ (ha.weaken Dp))
  hb hc (ac6 φ hh) (ac6 φ hh') hZ hu hv hn ha' hd' h₁ h₂ he
 have hA:δ (φ A₀)=0:=by
  rw[hδ _ (ha.weaken Dp),ha.silent Dp,map_zero]
 have h₄:=adv hf h hZ hv hn hd' hA
  (adx hδ (hh.weaken Dp) hl) (adx hδ (hh'.weaken Dp) hq)
  h₀ h₁' h₂' h₃'
 apply aci hp hH hδ (hh.weaken Dp) _ (mul_ne_zero hn hd') h₄
 rw[δ.leibniz,smul_eq_mul,smul_eq_mul]
 linear_combination φ P*h₁'
end aaa.Plane
end
end
section
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
def abH(d:Derivation ℤ E E):=dr d 1 (after (E:=E) 2)
theorem Flow.chain(hf:Flow φ d₀ D₀)(P:MvPolynomial Coord E):
  D₀ (φ P)=φ (abH d₀ P)+φ TT*φ (pd 2 P)+D₀ (φ TT)*φ (pd 3 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>
  rw[show φ (C c)=algebraMap E Φ c from φ.commutes c]
  simp only[abH,acD,hf.start,pderiv_C,one_mul,map_zero,mul_zero,add_zero]
  exact(φ.commutes _).symm
 | add p q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | mul_X p i hp=>
  have hv:D₀ (φ (MvPolynomial.X i))=φ (abH d₀ (MvPolynomial.X i)) +
    φ TT*φ (pd 2 (MvPolynomial.X i))+D₀ (φ TT)*φ (pd 3 (MvPolynomial.X i)):=by
   fin_cases i<;>simp[abH,acE,pderiv_X,after]
   · exact hf.next 0 Dp
   · exact hf.next 1 Dp
   · exact hf.next 2 Dp
  rw[map_mul,D₀.leibniz,smul_eq_mul,smul_eq_mul,hp,hv,(abH d₀).leibniz,
   smul_eq_mul,smul_eq_mul,pderiv_mul,pderiv_mul]
  simp only[map_add,map_mul]
  ring
theorem Flow.acN(hf:Flow φ d₀ D₀)(hp:active P 2):
  D₀ (φ P)=φ (abH d₀ P)+φ TT*φ (pd 2 P):=by
 rw[hf.chain,hp.silent (show(2:Coord)<3 by decide),map_zero,mul_zero,add_zero]
def middle(H:MvPolynomial Coord E):=pd 3 H-pd 3 (pd 3 H)*TT
def acM(H:MvPolynomial Coord E):=
 (H+H)-pd 3 (pd 3 H)*TT*TT-(middle H*TT+middle H*TT)
theorem acL(hh:abo w₁ n H)(hw:2*w₁ 3≤n):
  abo w₁ (n-2*w₁ 3) (pd 3 (pd 3 H))∧abo w₁ (n-w₁ 3) (middle H) ∧
  abo w₁ n (acM H):=by
 have ha:=((hh.pd 3).pd 3).mono (show n-w₁ 3-w₁ 3≤n-2*w₁ 3 by omega)
 have ht:abo w₁ (w₁ 3) TT:=abo.var 3
 have hb:abo w₁ (n-w₁ 3) (middle H):=(hh.pd 3).sub ((ha.mul ht).mono (by omega))
 have hl:=(hb.mul ht).mono (show n-w₁ 3+w₁ 3≤n by omega)
 exact⟨ha,hb,((hh.add hh).sub (((ha.mul ht).mul ht).mono (by omega))).sub (hl.add hl)⟩
theorem acC[CharP E 2130706433](hc:H.degreeOf 3<2130706433)
  (hd:pd 3 H=0):active H 2:=by
 intro i hi
 by_contra ht
 have he:i=3:=by omega
 subst i
 exact abG hc (mem_vars_iff_degreeOf_ne_zero.mp hi) hd
theorem acK[CharP E 2130706433](hw:abo Fin.val 6 H)(hb:H.totalDegree≤39):
  active (pd 3 (pd 3 H)) 0∧active (middle H) 2∧active (acM H) 2:=by
 obtain⟨h₁,h₂,h₃⟩:=acL hw Dp
 obtain⟨h₄,h₅,h₆⟩:=acL (abo.acJ hb) Dp
 have ha:active (pd 3 (pd 3 H)) 0:=acA h₁
 have hb':active (middle H) 2:=by
  apply acC (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (acP h₅)) Dp)
  rw[middle,map_sub,pderiv_mul,ha.silent (show(0:Coord)<3 by decide)]
  simp
 refine⟨ha,hb',acC (lt_of_le_of_lt
  ((degreeOf_le_totalDegree _ _).trans (acP h₆)) Dp) ?_⟩
 simp only[acM,map_sub,map_add,pderiv_mul,hb'.silent (show(2:Coord)<3 by decide),
  ha.silent (show(0:Coord)<3 by decide),pderiv_X_self]
 unfold middle
 ring
theorem abQ(P:MvPolynomial Coord E)(i:Coord):
  i.val*P.degreeOf i≤P.weightedTotalDegree Fin.val:=by
 by_cases hn:P=0
 · simp[hn]
 obtain⟨ν,hν,hv⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun u=>u i)
 have he:=congrArg (Finsupp.weight (@Fin.val 4)) (Finsupp.single_add_erase i ν)
 rw[map_add,Finsupp.weight_single,smul_eq_mul] at he
 rw[degreeOf_eq_sup,hv,mul_comm]
 exact le_trans (Nat.le_add_right ..) <| he.le.trans <| Finset.le_sup (f:=Finsupp.weight Fin.val) hν
theorem abp(hp:active P 1):
  P.weightedTotalDegree Fin.val≤P.degreeOf 1:=by
 refine Finset.sup_le fun ν hν=> ?_
 have he:ν 2=0:=by
  by_contra hn
  have:=hp 2 ((mem_vars_iff_mem_support _).mpr ⟨ν,hν,Finsupp.mem_support_iff.mpr hn⟩)
  contradiction
 have he':ν 3=0:=by
  by_contra hn
  have:=hp 3 ((mem_vars_iff_mem_support _).mpr ⟨ν,hν,Finsupp.mem_support_iff.mpr hn⟩)
  contradiction
 have hh:Finsupp.weight Fin.val ν=ν 1:=by
  rw[Finsupp.weight_eq_sum]
  simp[Fin.sum_univ_succ,he,he']
 rw[hh]
 exact degreeOf_le_iff.mp le_rfl _ hν
theorem acQ(h:active P 0):P.weightedTotalDegree Fin.val=0:=by
 have hw:=abp (h.weaken Dp)
 by_contra hn
 have:=h 1 (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
 contradiction
theorem acO[CharP E 2130706433]
  (hp:active P 2)(hd:P.degreeOf 2≤1):
  active (pd 2 P) 1∧active (P-SS*pd 2 P) 1∧P=P-SS*pd 2 P+SS*pd 2 P:=by
 have he:(pd 2 P).degreeOf 2=0:=Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one ..).trans (by omega))
 have hs:active (pd 2 P) 1:=abC (acB hp) he
 have hx:active SS 2:=by intro i hi;exact le_of_eq (by simpa using hi)
 refine⟨hs,abC (aca.mp ((aca.mpr hp).sub ((aca.mpr hx).mul
  (aca.mpr (acB hp))))) ?_,by ring⟩
 have hc:=degreeOf_sub_le 2 P (SS*pd 2 P)
 have hr:=degreeOf_mul_le 2 SS (pd 2 P)
 rw[degreeOf_X_self,he] at hr
 by_contra hn
 apply abG (by omega:(P-SS*pd 2 P).degreeOf 2<2130706433) hn
 rw[map_sub,pderiv_mul,hs.silent (show(1:Coord)<2 by decide),pderiv_X_self]
 ring
theorem acH(hφ:Fractions φ.toRingHom)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {x})
  (ht:axis φ 3∈IntermediateField.adjoin (base φ 2) {x})(y:Φ):
  y∈IntermediateField.adjoin (base φ 2) {x}:=by
 let L:=IntermediateField.adjoin (base φ 2) ({x}:Set Φ)
 have hc:floorRing φ≤L.toSubalgebra:=Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs)
 have hu (i:Coord):axis φ i∈L:=by
  by_cases h:i=3
  · subst i;exact ht
  exact hc (acG φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈L:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact hc (acF φ (aca.mp (abo.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hu i)
 obtain⟨P,Q,hq,he⟩:=hφ y
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
end aaa.Plane
end
end
section
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:abn Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
theorem Flow.ad5 [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:aab.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hdeg:Δ.degreeOf 2=1):
  pd 2 Δ∣(pd 1 (pd 2 Δ))^10:=by
 obtain⟨hl,hm,he⟩:=acO hΔ hdeg.le
 let F:=pd 2 Δ
 let U:=Δ-SS*F
 have hn:φ F≠0:=acb hp hH (hl.weaken Dp) (abG (by omega) (by omega))
 have hs₀:(φ G)^2=φ U+axis φ 2*φ F:=by
  rw[h₁];exact(congrArg φ he).trans (by rw[map_add,map_mul];rfl)
 let L:=IntermediateField.adjoin (base φ 2) ({φ G}:Set Φ)
 have hg₀:φ G∈L:=IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
 have hs':axis φ 2∈L:=by
  have hh:axis φ 2=((φ G)^2-φ U)/φ F:=(eq_div_iff hn).mpr (by rw[hs₀];ring)
  have hh₁:φ U∈L:=L.algebraMap_mem ⟨_,ac6 φ hm⟩
  have hh₂:φ F∈L:=L.algebraMap_mem ⟨_,ac6 φ hl⟩
  rw[hh]
  exact div_mem (sub_mem (pow_mem hg₀ 2) hh₁) hh₂
 have hv:floorRing φ≤L.toSubalgebra:=Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs')
 have ht':axis φ 3∈L:=by
  have he:axis φ 3=(φ G-φ B₁)/φ A₀:=by
   rw[eq_div_iff ha',h₂,map_add,map_mul,add_sub_cancel_right,mul_comm];rfl
  rw[he];exact div_mem (sub_mem hg₀ (hv (acF φ hb)))
   (hv (acF φ (ha.weaken Dp)))
 have hB:=abR B₁
 obtain⟨h₃,h₄,h₅⟩:=acO hb (by omega)
 have hv':φ G=φ A₀*D₀ (axis φ 2)+(φ (B₁-SS*pd 2 B₁)+axis φ 2*φ (pd 2 B₁)):=by
  rw[show D₀ (axis φ 2)=φ TT from hf.next 2 Dp,h₂,map_add,map_mul,map_sub,map_mul];unfold axis;ring
 have hx:abo Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
 have hx₀:abo Fin.val 4 F:=hx.pd 2
 have hx₁:abo Fin.val 6 U:=hx.sub ((abo.var 2).mul hx₀)
 have ht₀:F.degreeOf 1≤4:=by simpa using (abQ F 1).trans (show F.weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hx₀)
 have ht₁:U.degreeOf 1≤6:=by simpa using (abQ U 1).trans (show U.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hx₁)
 exact hf.adn hp hφ hH hd hg hz ht hs (acH hφ hs' ht' z) ha
  (ac6 φ h₄) (ac6 φ h₃) hl hm ha' hn ht₀ ht₁ hs₀ hv'
theorem abD (h:active P 1):P.degreeOf 2=0:=by
 by_contra hn
 have hh:=h 2 (mem_vars_iff_degreeOf_ne_zero.mpr hn)
 contradiction
theorem Flow.abM [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:aab.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hΔ':Δ=P*Q) (hn:Δ≠0)
  (hh:P.degreeOf 2<Q.degreeOf 2) (hsq:Squarefree P):
  P.weightedTotalDegree Fin.val≤2:=by
 have hdg:Δ.degreeOf 2=P.degreeOf 2+Q.degreeOf 2:=by
  rw[hΔ'] at hn ⊢
  exact degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
 by_cases hu:2≤Δ.degreeOf 2
 · rw[hΔ'] at hn hu hw
   exact(acS hn hh hu hw).1
 have he:Δ.degreeOf 2=1:=by omega
 have hD:=hf.ad5 hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he
 have h₀:active P 1:=abC
  (abB (by rwa[←hΔ']) (by rwa[←hΔ']:P*Q≠0)).1 (by omega)
 have he':pd 2 Δ=P*pd 2 Q:=by
  rw[hΔ',pderiv_mul,h₀.silent (show(1:Coord)<2 by decide),zero_mul,zero_add]
 have hx:pd 2 Δ≠0:=abG (by omega) (by omega)
 have hy:(pd 2 Δ).degreeOf 1≤4:=by
  have hh₀:abo Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
  have hh₁:abo Fin.val 4 (pd 2 Δ):=hh₀.pd 2
  simpa using (abQ (pd 2 Δ) 1).trans
   (show(pd 2 Δ).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hh₁)
 rw[he'] at hD hx hy
 exact(abp h₀).trans (aeG hsq hx hy hD)
def abO (d:Derivation ℤ E E) (A B:MvPolynomial Coord E):
  Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E):=
 A•abH d-B•(pd 2).restrictScalars ℤ
theorem abP (d:Derivation ℤ E E) (A B F:MvPolynomial Coord E):
  abO d A B F=A*abH d F-B*pd 2 F:=rfl
theorem Flow.abq (hp:aab.principal φ H) (hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0) (hf:Flow φ d₀ D₀) (hz:D₀ z=0)
  (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (hb:active B₁ 2) (hΔ:active Δ 2)
  (hg:φ G≠0) (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁):
  ∃Q:MvPolynomial Coord E,active Q 1∧Q≠0∧Δ∣(A₀*abH d₀ Δ-B₁*pd 2 Δ)^2*Q:=by
 have hw:active (A₀*abH d₀ Δ-B₁*pd 2 Δ) 2:=aca.mp
  ((aca.mpr (acg (ha.weaken Dp) hΔ.aef)).sub
   (aca.mpr (acg hb (acB hΔ))))
 have hb':active (A₀+A₀) 2:=
  aca.mp ((aca.mpr (ha.weaken Dp)).add (aca.mpr (ha.weaken Dp)))
 have hc':active (-(pd 2 Δ)) 2:=
  aca.mp ((aca.mpr (acB hΔ)).neg)
 apply hf.acW hp hφ hH hz ht hs hg hΔ hw (acF φ hb') (acF φ hc') h₁
 have hv:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.acN hΔ] at hv
 rw[map_sub,map_mul,map_mul,map_add,map_neg]
 have hg':=congrArg φ h₂
 rw[map_add,map_mul] at hg'
 linear_combination -φ A₀*hv+φ (pd 2 Δ)*hg'
theorem Flow.aeM [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:aab.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1) (hg':φ G≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧P.weightedTotalDegree Fin.val≤2 ∧
   U*(R*Q)=A₀*abH d₀ Δ-B₁*pd 2 Δ∧Q*V=abH d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.abq hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  abr (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=abH d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.abu hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (abJ hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hu':U*(R*Q)=abO d₀ A₀ B₁ (P*(R*Q)):=by rw[he,abP,hu]
 have hs':=abK (left_ne_zero_of_mul hn') hrq hrel hu'
 have hw':=hf.abM hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
 refine⟨R,P,Q,U,V,hr,he.symm,?_,hw',hu,hv⟩
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=abD (ha.weaken Dp)
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
 omega
end aaa.Plane
end
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:abn Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
def abv (d:Derivation ℤ E E) (A B:MvPolynomial Coord E):=
 abH d A*TT+(abH d B+TT*pd 2 B)
def abE (d:Derivation ℤ E E) (A B R P U V:MvPolynomial Coord E):=
 R*U*TT+V-2*(P*R)*abv d A B
theorem abF (he:Δ=P*(R*Q))
  (hu:U₂*(R*Q)=A₀*abH d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=abH d₀ Δ*B₁-pd 2 Δ*C₁):
  Q*abE d₀ A₀ B₁ R P U₂ V₂ =
   abH d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*abv d₀ A₀ B₁:=by
 unfold abE
 linear_combination TT*hu+hv+2*abv d₀ A₀ B₁*he
theorem Flow.acz (hf:Flow φ d₀ D₀)
  (ha:active A₀ 0) (hA:φ A₀≠0) (hb:active B₁ 2) (hΔ:active Δ 2)
  (h₁:φ G^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hg:φ G≠0) (h₃:Δ=B₁^2-A₀*C₁)
  (he:Δ=P*(R*Q))
  (hu:U₂*(R*Q)=A₀*abH d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=abH d₀ Δ*B₁-pd 2 Δ*C₁):
  φ (abE d₀ A₀ B₁ R P U₂ V₂)=φ (2*A₀*(P*R))*D₀ (φ TT):=by
 have hn:φ Δ≠0:=h₁ ▸ pow_ne_zero 2 hg
 have hnQ:φ Q≠0:=fun h=>hn (by rw[he,map_mul,map_mul,h,mul_zero,mul_zero])
 have hr:φ (abv d₀ A₀ B₁)=D₀ (φ G)-φ A₀*D₀ (φ TT):=by
  rw[h₂,map_add,map_mul,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
   hf.acN (ha.weaken Dp),hf.acN hb,ha.silent (show(0:Coord)<2 by decide)]
  simp only[abv,map_add,map_mul,map_zero]
  ring
 have h₅:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.acN hΔ] at h₅
 apply mul_left_cancel₀ hnQ
 rw[←map_mul,abF he hu hv,←h₂,map_sub,map_sub,map_mul,map_mul,
  map_mul,map_mul,hr]
 have h₆:Q*(2*A₀*(P*R))=2*A₀*Δ:=by rw[he];ring
 rw[←mul_assoc (φ Q),←map_mul φ Q,h₆,map_mul,map_mul]
 have h₂':=congrArg φ h₂
 rw[map_add,map_mul] at h₂'
 have h₃':=congrArg φ h₃
 rw[map_sub,map_pow,map_mul] at h₃'
 have h₇:φ (B₁*TT+C₁)= -φ G*φ TT:=by
  apply mul_left_cancel₀ hA
  rw[map_add,map_mul]
  linear_combination h₁+h₃'-(φ G+φ B₁)*h₂'
 rw[h₇,show φ 2=2 by rw[map_ofNat]]
 linear_combination -φ G*h₅+2*D₀ (φ G)*h₁
def aek (d:Derivation ℤ E E) (R S:MvPolynomial Coord E):aeH E Coord where
 D:=R
 R:=dr d 1 (after 3) R
 v:=fun i=>if i=3 then S else R*after 3 i
 value:=0
theorem ael (d:Derivation ℤ E E) (hD:abo w₁ a R)
  (hV:abo w₁ (w₁ 3+s) V₂) (h:a+t≤ s)
  (hc:w₁ 0≤ s)
  (hw:∀i,abo w₁ (w₁ i+t) (after 3 i:MvPolynomial Coord E)):
  (aek d R V₂).Small w₁ s:=by
 refine⟨hD.mono (by omega),(adX d 1 (after 3)
  (abo.one.mono (Nat.zero_le _)) hw hD).mono h,?_,hc⟩
 intro i
 simp only[aek]
 split
 · subst i;exact hV
 exact(hD.mul (hw i)).mono (by omega)
theorem aeE (hq:Q≠0) (hh:abo w₁ (Q.weightedTotalDegree w₁+n) (Q*P)):
  abo w₁ n P:=by
 by_cases hp:P=0
 · rw[hp];exact abo.zero
 have he:(Q*P).weightedTotalDegree w₁≤Q.weightedTotalDegree w₁+n:=
  Finset.sup_le_iff.mpr hh
 rw[weightedTotalDegree_mul _ _ _ hq hp] at he
 exact Finset.sup_le_iff.mp (Nat.le_of_add_le_add_left he:P.weightedTotalDegree w₁≤n)
theorem ad1
  (he:Δ=P*(R*Q)) (hn:Δ≠0)
  (hu:U₂*(R*Q)=A₀*abH d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=abH d₀ Δ*B₁-pd 2 Δ*C₁)
  (ha:abo w₁ (b-2*w₁ 3) A₀) (hb:abo w₁ (b-w₁ 3) B₁)
  (hc:abo w₁ b C₁)
  (hpr:abo w₁ a (P*R)) (h₀:2*w₁ 3≤b) (h₁:w₁ 2+t=w₁ 3)
  (h₂:a+(b-2*w₁ 3)+t≤ s) (h₃:w₁ 0≤ s)
  (h₄:w₁ 2≤Δ.weightedTotalDegree w₁)
  (hw:∀i,abo w₁ (w₁ i+t) (after 3 i:MvPolynomial Coord E)):
  (aek d₀ (2*A₀*(P*R)) (abE d₀ A₀ B₁ R P U₂ V₂)).Small w₁ s:=by
 let k:=Δ.weightedTotalDegree w₁
 have hD:abo w₁ k Δ:=Finset.sup_le_iff.mp le_rfl
 have next (i:Coord):abo w₁ (w₁ i+t) (after 2 i:MvPolynomial Coord E):=by
  by_cases h:i<2
  · simpa only[after,dite_eq_left h,dite_eq_left (show i<3 by omega)] using hw i
  simp only[after,dite_eq_right h];exact abo.zero
 have hS {n} {F:MvPolynomial Coord E} (h:abo w₁ n F):
   abo w₁ (n+t) (abH d₀ F):=adX d₀ _ _ (abo.one.mono (Nat.zero_le _)) next h
 have htwo:abo w₁ 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using abo.const (w:=w₁) (2:E)
 have he':Δ=P*R*Q:=by rw[he,mul_assoc]
 have hm:P*R*Q≠0:=he' ▸ hn
 have hq:=right_ne_zero_of_mul hm
 have hk:k≤Q.weightedTotalDegree w₁+a:=by
  unfold k
  rw[he',weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hm) hq,add_comm]
  exact Nat.add_le_add_left (show(P*R).weightedTotalDegree w₁≤a from Finset.sup_le_iff.mpr hpr) _
 have hx:abo w₁ (w₁ 3) TT:=abo.var 3
 have hkg:w₁ 2≤k:=h₄
 have hr:abo w₁ (b-w₁ 2) (abv d₀ A₀ B₁):=
  (((hS ha).mul hx).mono (by omega)).add (((hS hb).mono (by omega)).add
   ((hx.mul (hb.pd 2)).mono (by omega)))
 refine ael d₀ (((htwo.mul ha).mul hpr).mono (show 0+(b-2*w₁ 3)+a≤a+(b-2*w₁ 3) by omega))
  (aeE hq ?_) h₂ h₃ hw
 rw[abF he hu hv]
 exact((((hS hD).mul (((ha.mul hx).mono (by omega)).add hb)).mono (by omega)).sub
  (((hD.pd 2).mul (((hb.mul hx).mono (by omega)).add hc)).mono (by omega))).sub
   (((htwo.mul hD).mul hr).mono (by omega))
structure aeI (d:Derivation ℤ E E) (H:MvPolynomial Coord E) (b:ℕ)
  (R V:MvPolynomial Coord E):Prop where
 lower:active R 2
 first:(aek d R V).Small (fun _=>1) (3*b-5)
 second:(aek d R V).Small Fin.val 3
 regular:∀x:Coord→E,eval x H=0→eval x (pd 3 H)≠0→eval x (pd 3 (pd 3 H))≠0→eval x R≠0
 adO:H∣pd 3 H*V+R*dr d 1 (after 3) H
theorem aeK (d:Derivation ℤ E E) (P:MvPolynomial Coord E):
  dr d 1 (after 3) P=abH d P+TT*pd 2 P:=by
 simp only[abH,aeJ,aeL (i:=2) (a:=3) Dp]
 simp[add_mul,Finset.sum_add_distrib,ite_mul]
<;>ring
theorem aed (hp:aab.principal φ H) (hH:φ (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hv:φ V₂=φ R*D₀ (φ TT)):
  H∣pd 3 H*V₂+R*dr d₀ 1 (after 3) H:=by
 apply(hp _).mp
 have he:φ H=0:=(hp _).mpr dvd_rfl
 have hh:=hf.chain H
 rw[he,map_zero] at hh
 rw[map_add,map_mul,map_mul,hv,aeK,map_add,map_mul]
 linear_combination -φ R*hh
theorem aee [CharP E 2130706433]
  (he:Δ=P*(R*Q)) (h:Δ=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H))
  (x:Coord→E) (h₁:eval x H=0) (h₂:eval x (pd 3 H)≠0)
  (h₃:eval x (pd 3 (pd 3 H))≠0):
  eval x (2*pd 3 (pd 3 H)*(P*R))≠0:=by
 have hv:=congrArg (eval x) (h.symm.trans he)
 rw[map_sub,map_pow,map_mul,map_add,h₁,add_zero,mul_zero,sub_zero,
  ←mul_assoc P,map_mul] at hv
 have hn:=left_ne_zero_of_mul (show eval x (P*R)*eval x Q≠0 from hv ▸ pow_ne_zero 2 h₂)
 have htwo:(2:E)≠0:=by
  simpa only[Nat.cast_ofNat] using (show(↑(2:ℕ):E)≠0 by
   rw[Ne,CharP.cast_eq_zero_iff E 2130706433];decide)
 rw[map_mul,map_mul,map_ofNat];exact mul_ne_zero (mul_ne_zero htwo h₃) hn
theorem aeD (P:MvPolynomial Coord E):
  P.weightedTotalDegree (fun _=>1)=P.totalDegree:=by
 apply le_antisymm
 · exact Finset.sup_le_iff.mpr (abo.acJ le_rfl)
 exact acP (Finset.sup_le_iff.mp le_rfl)
theorem Flow.aeN [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:aab.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:abo Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤17):
  ∃R V,aeI d₀ H b R V:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=acM H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ acM middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=acX ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=acK hw (hb.trans (by omega))
 have hAn:φ A≠0:=acb hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact aca.mp ((aca.mpr (acg hB hB)).sub
   (aca.mpr (acg (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=acL hw Dp
 have hc':abo Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hu,hv⟩:=hf.aeM hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=abE d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(abB (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=acg (acg
  (aca.mp (by simpa only[map_ofNat] using abo.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.acz hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 refine⟨L,F,hL,?_,?_,aee hf₁ he,aed hp hH hf hV⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=acL (abo.acJ hb) (show 2*1≤b by omega)
   have h₀:Δ.totalDegree≤2*b-2:=by
    apply acP
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
   have hpr:(P*R).totalDegree≤2*b-3:=by
    rw[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
    have hh:=degreeOf_le_totalDegree Q 2
    omega
   exact ad1 hf₁ hn hu hv ha₁ hb₁ hc₁ (abo.acJ hpr)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[aeD];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (adL 3)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=acQ hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 have hpr:abo Fin.val 2 (P*R):=
  (show abo Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show abo Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 exact ad1 hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=abR Δ;change 2≤_;omega) (adK 3)
end aaa.Plane
end
end
section
/-! A dimension bound for three independent directions on a hypersurface. -/
noncomputable section
namespace aaa.Plane
open aaf Finset Module MvPolynomial abk.Geometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {x y z:Φ}{m t l:ℕ}{v:Fin l→Φ}
private def dea(a:ℕ):=adI.entries a (3*a) a
private theorem dee{a:ℕ}{e:adI.Shape}:
  e∈dea a↔e.degree≤a:=by
 rw[dea,adI.entry,adI.ad8,adI.adW]
 omega
private theorem deh(E:Type)[Field E](a:ℕ):
  finrank E (restrictTotalDegree Coord E a)=(dea a).card:=by
 have he:restrictTotalDegree Coord E a =
   restrictSupport E (↑(dea a):Set adI.Shape):=by
  unfold restrictTotalDegree
  congr 1
  ext e
  exact dee.symm
 rw[he,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
/-- In a layer of fixed total degree the first three exponents determine the last. -/
private theorem ded(a b:ℕ):
  (dea (a+b)).card≤b*(a+b+1)^3+(dea a).card:=by
 have hs:dea a⊆dea (a+b):=fun _ he=>
  dee.mpr ((dee.mp he).trans (Nat.le_add_right ..))
 rw[←card_sdiff_add_card_eq_card hs]
 refine Nat.add_le_add_right ?_ _
 let T:=dea (a+b) \ dea a
 have hT (e:T):a<e.val.degree∧e.val.degree≤a+b:=by
  have he:=mem_sdiff.mp e.property
  exact⟨lt_of_not_ge (fun h=>he.2 (dee.mpr h)),dee.mp he.1⟩
 let code (e:T):Fin b×Fin (a+b+1)×Fin (a+b+1)×Fin (a+b+1):=
  ⟨⟨e.val.degree-(a+1),by have:=hT e;omega⟩,
   ⟨e.val 0,by have:=(hT e).2;rw[adI.adW] at this;omega⟩,
   ⟨e.val 1,by have:=(hT e).2;rw[adI.adW] at this;omega⟩,
   ⟨e.val 2,by have:=(hT e).2;rw[adI.adW] at this;omega⟩⟩
 have hinj:Function.Injective code:=by
  intro e f hef
  have he:=hT e
  have hf:=hT f
  simp only[code,Prod.mk.injEq,Fin.mk.injEq] at hef
  rw[adI.adW] at he hf
  simp only[adI.adW] at hef
  apply Subtype.ext
  ext i
  fin_cases i<;>simp only[Fin.zero_eta,Fin.reduceFinMk]<;>omega
 have h:=Fintype.card_le_of_injective code hinj
 simp only[Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at h
 convert h using 1
 ring
/-- Multiplication by the equation identifies the kernel in the truncated space. -/
private theorem deb(hp:aab.principal φ H)(hh:H≠0)(a:ℕ):
  finrank E ((restrictTotalDegree Coord E (a+H.totalDegree)).map φ.toLinearMap) ≤
   H.totalDegree*(a+H.totalDegree+1)^3:=by
 have hk:restrictTotalDegree Coord E (a+H.totalDegree)⊓LinearMap.ker φ.toLinearMap =
   (restrictTotalDegree Coord E a).map (LinearMap.mulLeft E H):=by
  ext F
  rw[Submodule.mem_inf,LinearMap.mem_ker,mem_restrictTotalDegree]
  change F.totalDegree≤a+H.totalDegree∧φ F=0↔_
  rw[hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    refine⟨G,?_,rfl⟩
    by_cases hG:G=0
    · rw[hG];exact zero_mem _
    rw[totalDegree_mul_of_isDomain hh hG] at hF
    apply(mem_restrictTotalDegree Coord a G).mpr
    omega
  rintro ⟨G,hG,rfl⟩
  have hg:=(mem_restrictTotalDegree Coord a G).mp hG
  exact⟨(totalDegree_mul H G).trans (by omega),dvd_mul_right _ G⟩
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ h=>mul_left_cancel₀ hh h
 have hg:=(φ.toLinearMap.domRestrict
  (restrictTotalDegree Coord E (a+H.totalDegree))).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hk,aab.ahM _ hx,
  deh,deh] at hg
 exact Nat.le_of_add_le_add_right (hg.trans_le (ded a H.totalDegree))
private theorem dd9{J:Type} [Fintype J]{u:J→Φ}{a:ℕ}
  (hp:aab.principal φ H)(hh:H≠0)(hi:LinearIndependent E u)
  (hu:∀j,u j∈ag9 φ (fun _=>1) (fun _=>1) a a):
  Fintype.card J≤H.totalDegree*(a+H.totalDegree+1)^3:=by
 have hs:Submodule.span E (Set.range u) ≤
   (restrictTotalDegree Coord E (a+H.totalDegree)).map φ.toLinearMap:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  obtain⟨P,hP,_,he⟩:=hu j
  exact⟨P,(mem_restrictTotalDegree _ _ _).mpr
   ((acP hP).trans (Nat.le_add_right ..)),he⟩
 have ht:=(Submodule.finrank_mono hs).trans (deb hp hh a)
 rw[finrank_span_eq_card hi] at ht
 exact ht
/-- The four families have a common denominator at each scale. Take the scale large
enough to absorb the fixed costs into one more block of degree `n*t`. -/
theorem dd8(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hm:0< m)(ht:0<t)
  (hx:aOL φ (fun _=>1) x m t)
  (hy:aOL φ (fun _=>1) y m t)
  (hz:aOL φ (fun _=>1) z 1 1)
  (hi:∀r s:ℕ,LinearIndependent E
   (fun i:Fin l×Fin r×Fin r×Fin s=>
    v i.1*x^i.2.1.val*y^i.2.2.1.val*z^i.2.2.2.val)):
  l*m*m≤100*H.totalDegree*t*t:=by
 have hh:H≠0:=by
  intro he
  rw[he,map_zero,map_zero] at hn
  exact hn rfl
 obtain⟨a,d,hd,_,hv⟩:=aNM (w₁:=fun _=>1) (w₂:=fun _=>1) hφ
  (S:=Submodule.span E (Set.range v)) (Submodule.fg_span (Set.finite_range _))
 obtain⟨b,hb⟩:=hx
 obtain⟨c,hc⟩:=hy
 obtain⟨e,he⟩:=hz
 let n:=a+b+c+e+H.totalDegree+1
 have hn':0<n:=Nat.succ_pos _
 obtain⟨dx,hdx,hx⟩:=hb n
 obtain⟨dy,hdy,hy⟩:=hc n
 obtain⟨dz,hdz,hz⟩:=he (n*t)
 simp only[Nat.mul_one] at hz
 let A:=a+(n*t+b)+(n*t+c)+(n*t+e)
 have hs:=dd9 (a:=A) hp hh
  (aOU (hi (n*m) (n*t)) (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hdx) hdy) hdz))
  (fun i=>by
   change d*dx*dy*dz*(v i.1*x^i.2.1.val*y^i.2.2.1.val*z^i.2.2.2.val)∈_
   rw[mul_mul_mul_comm,mul_mul_mul_comm (d*dx) dy,mul_mul_mul_comm d dx]
   exact combine (combine (combine
    (hv _ (Submodule.subset_span (Set.mem_range_self i.1))) (hx _ i.2.1.isLt.le))
    (hy _ i.2.2.1.isLt.le)) (hz _ i.2.2.2.isLt.le))
 simp only[Fintype.card_prod,Fintype.card_fin] at hs
 have hA:A+H.totalDegree+1≤4*(n*t):=by
  have hnt:=Nat.le_mul_of_pos_right n ht
  unfold A
  have hn'':a+b+c+e+H.totalDegree+1=n:=rfl
  omega
 apply Nat.le_of_mul_le_mul_right _ (show 0<n^3*t by positivity)
 calc
  _=l*(n*m*(n*m*(n*t))):=by ring
  _≤H.totalDegree*(A+H.totalDegree+1)^3:=hs
  _≤H.totalDegree*(4*(n*t))^3:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)
  _=64*H.totalDegree*t*t*(n^3*t):=by ring
  _≤_:=by gcongr<;>decide
end aaa.Plane
end
end
section
/-! A pair of directions fixed by suitable derivations cannot be independent at low cost. -/
noncomputable section
namespace aaa.Plane
open aaf Finset Module MvPolynomial abk.Geometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {x y z w:Φ}{m t p:ℕ}{Δ:Derivation ℤ Φ Φ}
open AlgebraicIndependent in
private theorem vkc{s:Set Φ}:
  z∉(matroid E Φ).closure s↔Transcendental (IntermediateField.adjoin E s) z:=by
 rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
  Transcendental,IntermediateField.isAlgebraic_adjoin_iff]
/- Exchange first with x, then with y. At least one of the two axes is still free. -/
open AlgebraicIndependent in
private theorem vkb(hp:aab.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (htrans:Transcendental (base φ 2) x)(y:Φ):
  ∃i:Coord,i<2 ∧
   Transcendental (IntermediateField.adjoin E {x,y}) (axis φ (1-i)):=by
 let M:=matroid E Φ
 let u:=axis φ 0
 let v:=axis φ 1
 have hi:=independent hp hn
 have hu:u∉M.closure ∅ := by
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty]
  exact fun h=>hi.transcendental 0 (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
 have hv:v∉M.closure {u}:=by
  have h:=hi.transcendental_adjoin (i:=1) (s:={0}) (by decide)
  rw[Set.image_singleton] at h
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
  exact h
 have hx:x∉M.closure {v,u}:=by
  have hs:({v,u}:Set Φ)⊆axis φ '' aCv 2:=by
   rw[Set.insert_subset_iff,Set.singleton_subset_iff]
   exact⟨⟨1,⟨by decide,by decide⟩,rfl⟩,⟨0,⟨by decide,by decide⟩,rfl⟩⟩
  exact fun h=>(vkc.mpr htrans) (M.closure_subset_closure hs h)
 have hux:u∉M.closure {x}:=by
  intro h
  have ins (q:Φ):insert q (∅ : Set Φ)={q}:=by ext;simp
  have hxu:=Matroid.mem_closure_insert (f:=x) hu (by rw[ins];exact h)
  rw[ins] at hxu
  exact hx (M.closure_subset_closure (Set.subset_insert v {u}) hxu)
 have hvx:v∉M.closure {x,u}:=fun h=>hx (Matroid.mem_closure_insert hv h)
 rw[Set.pair_comm x y]
 by_cases h:u∈M.closure {y,x}
 · have he:M.closure {u,x}=M.closure {y,x}:=
    Matroid.closure_insert_congr ⟨h,hux⟩
   rw[Set.pair_comm u x] at he
   rw[he] at hvx
   exact⟨0,by decide,vkc.mp hvx⟩
 exact⟨1,by decide,vkc.mp h⟩
private theorem vkd[CharP Φ p]
  (hx:Transcendental E x)(hy:Transcendental (IntermediateField.adjoin E {x}) y)
  (hz:Transcendental (IntermediateField.adjoin E {x,y}) z)
  (hd:ac9 E Δ)(hdx:Δ x=0)(hdy:Δ y=0)(hdz:Δ z=0)(hdw:Δ w≠0)
  (r s:ℕ):LinearIndependent E (fun i:Fin p×Fin r×Fin r×Fin s=>
   w^i.1.val*x^i.2.1.val*y^i.2.2.1.val*z^i.2.2.2.val):=by
 have hxy:LinearIndependent E (fun i:Fin r×Fin r=>x^i.1.val*y^i.2.val):=
  aO9 (aPc hy r) (aPc hx r)
   (fun i=>pow_mem (IntermediateField.mem_adjoin_simple_self E x) i.val)
 have hxyz:LinearIndependent E (fun i:Fin r×Fin r×Fin s=>
   x^i.1.val*y^i.2.1.val*z^i.2.2.val):=by
  have h:=aO9 (aPc hz s) hxy (fun i=>
   mul_mem (pow_mem (IntermediateField.mem_adjoin_pair_left E x y) _)
    (pow_mem (IntermediateField.mem_adjoin_pair_right E x y) _))
  exact h.comp (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm.injective
 let L:=IntermediateField.adjoin E {x,y,z}
 have hL:ac9 L Δ:=by
  refine hd.adjoin ?_
  simp only[Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro _ (rfl|rfl|rfl)<;>assumption
 have hxL:x∈L:=IntermediateField.subset_adjoin E _ (by simp)
 have hyL:y∈L:=IntermediateField.subset_adjoin E _ (by simp)
 have hzL:z∈L:=IntermediateField.subset_adjoin E _ (by simp)
 have hi:=tensor (hL.powers (n:=p) hdw le_rfl) hxyz (fun i=>
  mul_mem (mul_mem (pow_mem hxL _) (pow_mem hyL _)) (pow_mem hzL _))
 simpa only[mul_assoc] using hi
theorem u8J[CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hm:0< m)(ht:0<t)
  (hx:aOL φ (fun _=>1) x m t)
  (hy:aOL φ (fun _=>1) y m t)
  (ad3:100*H.totalDegree*t*t<2130706433*m*m)
  (htrans:Transcendental (base φ 2) x)
  (hdel:∀i:Coord,i<2→ ∃Δ:Derivation ℤ Φ Φ,
   ac9 E Δ∧Δ x=0∧Δ y=0∧Δ (axis φ i)=1∧Δ (axis φ (1-i))=0):
  IsAlgebraic (IntermediateField.adjoin E {x}) y:=by
 by_contra h
 have tx:Transcendental E x:=htrans.restrictScalars (algebraMap E (base φ 2)).injective
 have ty:Transcendental (IntermediateField.adjoin E {x}) y:=h
 obtain⟨i,hi,tz⟩:=vkb hp hn htrans y
 obtain⟨D,hd,hdx,hdy,hdw,hdz⟩:=hdel i hi
 exact ad3.not_ge (dd8 hp hφ hn hm ht hx hy (aO5 φ (fun _=>1) (1-i))
  (v:=fun j:Fin 2130706433=>axis φ i^j.val)
  (vkd tx ty tz hd hdx hdy hdz (hdw.trans_ne one_ne_zero)))
end aaa.Plane
end
end
section
noncomputable section
namespace aaa.Plane
set_option backward.isDefEq.respectTransparency false
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {x z w:Φ}{δ D:Derivation ℤ Φ Φ}
section
open Polynomial
variable{K:IntermediateField E Φ}{u v:Φ}
/-- The two dimensional span used for derivatives of coefficients. -/
private def nd7(K:IntermediateField E Φ)(x u:Φ):Prop:=
 ∃a b:Φ,a∈K∧b∈K∧u=a+x*b
private theorem nd7.add(hu:nd7 K x u)(hv:nd7 K x v):
  nd7 K x (u+v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hu
 obtain⟨c,d,hc,hd,rfl⟩:=hv
 exact⟨a+c,b+d,add_mem ha hc,add_mem hb hd,by ring⟩
private theorem nd7.sub(hu:nd7 K x u)(hv:nd7 K x v):
  nd7 K x (u-v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hu
 obtain⟨c,d,hc,hd,rfl⟩:=hv
 exact⟨a-c,b-d,sub_mem ha hc,sub_mem hb hd,by ring⟩
private theorem nd7.mul(hu:nd7 K x u)(hv:v∈K):
  nd7 K x (u*v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hu
 exact⟨a*v,b*v,mul_mem ha hv,mul_mem hb hv,by ring⟩
private theorem neb(ht:Transcendental K z)
  (hnot:∀P Q:Polynomial K,P.natDegree≤2→Q.natDegree≤2 →
   aeval z Q≠0→x*aeval z Q≠aeval z P)
  {r s t:Φ}(hr:nd7 K x r)(hs:nd7 K x s)(ht':nd7 K x t)
  (he:r*z^2+s*z+t=0):r=0∧s=0∧t=0:=by
 let f (a b c:K):=C a*Polynomial.X^2+C b*Polynomial.X+C c
 have hd (a b c:K):(f a b c).natDegree≤2:=by
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
   ((natDegree_C_mul_le ..).trans ?_) ((natDegree_C_mul_le ..).trans ?_)) ?_<;>simp
 have hev (a b c:K):aeval z (f a b c)=(a:Φ)*z^2+(b:Φ)*z+(c:Φ):=by
  simp only[f,map_add,map_mul,map_pow,aeval_C,aeval_X]
  rfl
 have hzero (a b c:K) (h:aeval z (f a b c)=0):
   (a:Φ)=0∧(b:Φ)=0∧(c:Φ)=0:=by
  have hp:f a b c=0:=transcendental_iff_injective.mp ht (by rw[h,map_zero])
  have h₂:a=0:=by simpa[f,coeff_C_mul,coeff_X_pow] using congrArg (fun p:Polynomial K=>p.coeff 2) hp
  have h₁:b=0:=by simpa[f,coeff_C_mul,coeff_X_pow] using congrArg (fun p:Polynomial K=>p.coeff 1) hp
  have h₀:c=0:=by simpa[f,coeff_C_mul,coeff_X_pow] using congrArg (fun p:Polynomial K=>p.coeff 0) hp
  exact⟨congrArg Subtype.val h₂,congrArg Subtype.val h₁,congrArg Subtype.val h₀⟩
 obtain⟨a,d,ha,hd',rfl⟩:=hr
 obtain⟨b,e,hb,he',rfl⟩:=hs
 obtain⟨c,g,hc,hg,rfl⟩:=ht'
 let P:=f ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
 let Q:=f ⟨d,hd'⟩ ⟨e,he'⟩ ⟨g,hg⟩
 have hi:aeval z P+x*aeval z Q=0:=by
  simp only[P,Q,hev]
  linear_combination he
 have hQ:aeval z Q=0:=by
  by_contra h
  exact hnot (-P) Q (by rw[natDegree_neg];exact hd ..) (hd ..) h
   (by rw[map_neg];exact eq_neg_of_add_eq_zero_right hi)
 rw[hQ,mul_zero,add_zero] at hi
 obtain⟨h₀,h₁,h₂⟩:=hzero _ _ _ hi
 obtain⟨h₃,h₄,h₅⟩:=hzero _ _ _ hQ
 dsimp only at h₀ h₁ h₂ h₃ h₄ h₅
 simp only[h₀,h₁,h₂,h₃,h₄,h₅,mul_zero,add_zero,and_self]
end
private theorem nea{K:IntermediateField E Φ}
  (hD:∀a∈K,nd7 K x (D a))
  (hz:D z=0)(hw:D w=0)
  (ht:Transcendental K z)(ht':Transcendental K w)
  (hx:w∈IntermediateField.adjoin K {z})(hy:z∈IntermediateField.adjoin K {w})
  (hnot:∀P Q:Polynomial K,P.natDegree≤2→Q.natDegree≤2 →
   Polynomial.aeval z Q≠0→x*Polynomial.aeval z Q≠Polynomial.aeval z P):
  ∃a b c d:Φ,a∈K∧b∈K∧c∈K∧d∈K ∧
   D a=0∧D b=0∧D c=0∧D d=0∧w*(c*z+d)=a*z+b∧c*z+d≠0:=by
 obtain⟨a,b,c,d,he,hn⟩:=abU ht hx hy
 change w*((c:Φ)*z+(d:Φ))=(a:Φ)*z+(b:Φ) at he
 change (c:Φ)*z+(d:Φ)≠0 at hn
 by_cases hc:(c:Φ)=0
 · rw[hc,zero_mul,zero_add] at he hn
   let A:=(a:Φ)/(d:Φ)
   let B:=(b:Φ)/(d:Φ)
   have hA:A∈K:=div_mem a.property d.property
   have hB:B∈K:=div_mem b.property d.property
   have hi:w=A*z+B:=by
    unfold A B
    field_simp
    linear_combination he
   have h:=congrArg D hi
   simp only[map_add,D.leibniz,hz,hw,smul_zero,zero_add,smul_eq_mul] at h
   have h0:nd7 K x 0:=⟨0,0,zero_mem _,zero_mem _,by simp⟩
   obtain⟨_,hu,hv⟩:=neb ht hnot h0 (hD A hA) (hD B hB)
    (by linear_combination -h)
   exact⟨A,B,0,1,hA,hB,zero_mem _,one_mem _,hu,hv,map_zero D,D.map_one_eq_zero,
    by simpa only[zero_mul,zero_add,mul_one] using hi,by simp⟩
 let A:=(a:Φ)/(c:Φ)
 let B:=(b:Φ)/(c:Φ)
 let T:=(d:Φ)/(c:Φ)
 have hA:A∈K:=div_mem a.property c.property
 have hB:B∈K:=div_mem b.property c.property
 have hT:T∈K:=div_mem d.property c.property
 have hi:w*(z+T)=A*z+B:=by
  unfold A B T
  field_simp
  linear_combination he
 have hne:z+T≠0:=by
  intro h
  apply hn
  unfold T at h
  field_simp at h
  linear_combination h
 have h:=congrArg D hi
 simp only[map_add,D.leibniz,hz,hw,smul_zero,zero_add,add_zero,smul_eq_mul] at h
 have ha:=hD A hA
 have hb:=hD B hB
 have ht₀:=hD T hT
 obtain⟨hu,hv,_⟩:=neb ht hnot ha (((ha.mul hT).add hb).sub (ht₀.mul hA))
  ((hb.mul hT).sub (ht₀.mul hB)) (by linear_combination D T*hi-(z+T)*h)
 have hwa:w-A≠0:=by
  intro h'
  rw[sub_eq_zero.mp h'] at ht'
  exact ht' (show IsAlgebraic K (algebraMap K Φ ⟨A,hA⟩) from isIntegral_algebraMap.isAlgebraic)
 have h':(w-A)*D T=0:=by
  linear_combination h+hv+(z-T)*hu
 have hv:=(mul_eq_zero.mp h').resolve_left hwa
 have hb':D B=0:=by simpa only[hu,hv,mul_zero,zero_add,add_zero] using h.symm
 exact⟨A,B,1,T,hA,hB,one_mem _,hT,hu,hb',D.map_one_eq_zero,hv,
  by rwa[one_mul],by rwa[one_mul]⟩
open aaf Gauge abm MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}
local notation "K" => Plane.base φ 2
/-- Normalizing by the separant preserves the entire kernel of the derivation. -/
private theorem nd9(hd:aeO φ H d₀ δ)(hn:φ (pderiv 3 H)≠0):
  ∃D₀,Flow φ d₀ D₀∧ ∀y,δ y=0↔D₀ y=0:=by
 let s:=φ (pderiv 3 H)
 have he (P:MvPolynomial Coord E):
   (s⁻¹•δ) (φ P)=s⁻¹*φ (aaf.shift d₀ H P):=congrArg (s⁻¹ * ·) (hd P)
 refine⟨s⁻¹•δ,⟨?_,?_⟩,?_⟩
 · intro c
   rw[←φ.commutes,←φ.commutes,he,aaf.shift,Implicit.delta]
   change s⁻¹*φ (dr d₀ _ _ (C c))=φ (C (d₀ c))
   rw[acD,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
 · intro i hi
   rw[axis,he,aaf.shift,Implicit.delta,acE,Implicit.W,ite_eq_right hi.ne,sub_zero,
    after,dite_eq_left hi,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
   rfl
 intro y
 change δ y=0↔s⁻¹*δ y=0
 rw[mul_eq_zero,or_iff_right (inv_ne_zero hn)]
/-- When the third axis has no quadratic quotient in the invariant generator,
the transition to another invariant generator has invariant coefficients. -/
theorem nd8(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hz:δ z=0)(hw:δ w=0)
  (ht:Transcendental K z)(ht':Transcendental K w)
  (hx:w∈IntermediateField.adjoin K {z})(hy:z∈IntermediateField.adjoin K {w})
  (hnot:∀P Q:Polynomial K,P.natDegree≤2→Q.natDegree≤2 →
   Polynomial.aeval z Q≠0→axis φ 2*Polynomial.aeval z Q≠Polynomial.aeval z P):
  ∃a b c d:Φ,a∈K∧b∈K∧c∈K∧d∈K ∧
   δ a=0∧δ b=0∧δ c=0∧δ d=0∧w*(c*z+d)=a*z+b∧c*z+d≠0:=by
 obtain⟨D₀,hf,he⟩:=nd9 hd hn
 obtain⟨L,hL,_⟩:=adk hp hφ hn
 have hD (a:Φ) (ha:a∈K):nd7 K (axis φ 2) (D₀ a):=
  ⟨adr φ D₀ L a,L a,hf.adt hL ha,hL.adl ha,
   by rw[ads,sub_add_cancel]⟩
 obtain⟨a,b,c,d,ha,hb,hc,hd',h₁,h₂,h₃,h₄,hi,hne⟩:=
  nea hD ((he z).mp hz) ((he w).mp hw) ht ht' hx hy hnot
 exact⟨a,b,c,d,ha,hb,hc,hd',(he a).mpr h₁,(he b).mpr h₂,(he c).mpr h₃,(he d).mpr h₄,hi,hne⟩
end aaa.Plane
end
end
section
noncomputable section
namespace aaa.Plane
set_option backward.isDefEq.respectTransparency false
open aaf Gauge abm MvPolynomial abk.Geometry Module
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {z w:Φ}{δ:Derivation ℤ Φ Φ}
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{m t:ℕ}
local notation "K" => Plane.base φ 2
private theorem ned{i:Coord}{D L:Derivation ℤ Φ Φ}
  (hD:Partial φ i D)(hL:Partial φ i L){a:Φ}(ha:a∈K):D a=L a:=by
 have h:ac9 E (D-L):=by
  intro k
  rw[sub_apply,hD.quiet,hL.quiet,sub_self]
 have h':ac9 K (D-L):=by
  apply h.adjoin
  rintro _ ⟨j,⟨_,hj⟩,rfl⟩
  rw[sub_apply]
  by_cases he:j=i
  · subst j
    rw[hD.own,hL.own,sub_self]
  rw[hD.adu j ⟨he,hj⟩,hL.adu j ⟨he,hj⟩,sub_self]
 exact sub_eq_zero.mp (h' ⟨a,ha⟩)
/-- Take the first two coordinate derivatives while keeping both invariant generators fixed. -/
theorem nec[CharP Φ 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:aeO φ H d₀ δ)
  (hz:δ z=0)(hw:δ w=0)
  (ht:Transcendental K z)(ht':Transcendental K w)
  (hx:w∈IntermediateField.adjoin K {z})(hy:z∈IntermediateField.adjoin K {w})
  (hnot:∀P Q:Polynomial K,P.natDegree≤2→Q.natDegree≤2 →
   Polynomial.aeval z Q≠0→axis φ 2*Polynomial.aeval z Q≠Polynomial.aeval z P)
  (hv:H.totalDegree<2130706433)(hr:aOL φ (fun _=>1) z m t)
  (hm:0< m)(htot:H.totalDegree*t<2130706433):
  ∀i:Fin 4,i<2→ ∃Δ:Derivation ℤ Φ Φ,ac9 E Δ∧Δ z=0∧Δ w=0 ∧
   Δ (axis φ i)=1∧Δ (axis φ (if i=0 then 1 else 0))=0:=by
 obtain⟨a,b,c,d,ha,hb,hc,hd',h₁,h₂,h₃,h₄,he,hne⟩:=
  nd8 hp hφ hn hd hz hw ht ht' hx hy hnot
 obtain⟨L,hL⟩:=aOX hp hφ hn
 have hcut:Cut φ 2 (fun _=>1) H.totalDegree:=
  ag4 (by decide) (by decide) (by decide) (abo.acJ le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hLz:L z≠0:=fun h=>
  ht (hcut.aNI hφ hr hm htot hL.base h (hL.own.trans_ne one_ne_zero))
 intro i hi
 let j:Fin 3:=⟨i.val,by omega⟩
 have hj:j.castSucc=i:=rfl
 have hpartial (u:Φ) (hu:u∈K) (hu':δ u=0):
   ∃D,Partial φ i D∧D u=0:=by
  have hv':IsAlgebraic K u:=
   show IsAlgebraic K (algebraMap K Φ ⟨u,hu⟩) from isIntegral_algebraMap.isAlgebraic
  have h:=aPl hp hφ hn hd hv hv' hu' j
  rwa[hj] at h
 obtain⟨D,hD,_⟩:=hpartial a ha h₁
 let Δ:=D-(D z/L z)•L
 have hΔ (u:Φ):Δ u=D u-(D z/L z)*L u:=rfl
 have hΔz:Δ z=0:=by rw[hΔ,div_mul_cancel₀ _ hLz,sub_self]
 have hfix (u:Φ) (hu:u∈K) (hu':δ u=0):Δ u=0:=by
  obtain⟨D',hD',hDu⟩:=hpartial u hu hu'
  have hLu:L u=0:=hL.base ⟨u,hu⟩
  rw[hΔ,ned hD hD' hu,hDu,hLu,mul_zero,sub_zero]
 refine⟨Δ,?_,hΔz,?_,?_,?_⟩
 · intro k
   rw[hΔ,hD.quiet,hL.quiet,mul_zero,sub_zero]
 · have h:=congrArg Δ he
   simp only[map_add,Δ.leibniz,hΔz,hfix a ha h₁,hfix b hb h₂,hfix c hc h₃,
    hfix d hd' h₄,smul_zero,zero_add,smul_eq_mul,mul_zero,add_zero] at h
   exact(mul_eq_zero.mp h).resolve_left hne
 · rw[hΔ,hD.own,hL.adu i ⟨by omega,by omega⟩,mul_zero,sub_zero]
 split<;>rw[hΔ,hD.adu _ ⟨by omega,by omega⟩,hL.adu _ ⟨by omega,by omega⟩,
  mul_zero,sub_zero]
end aaa.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P Q:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ D:Derivation ℤ Φ Φ}
 {x y z:Φ}{c n m:ℕ}{b:Bool}
namespace a6s
theorem a6u{r:Φ}(hr:r∈aPO φ):
  ∃P Q:MvPolynomial Coord E,P.degreeOf 3=0∧Q.degreeOf 3=0∧φ Q≠0∧φ P=r*φ Q:=by
 obtain⟨a,b,hab⟩:=(IntermediateField.mem_adjoin_simple_iff (base φ 2) r).mp hr
 have h (f:Polynomial (base φ 2)):Polynomial.aeval (axis φ 2) f∈floorRing φ:=by
  rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval];exact⟨_,rfl⟩
 by_cases hb:Polynomial.aeval (axis φ 2) b=0
 · exact⟨0,1,by simp,by simp,by simp,by simp[hab,hb]⟩
 obtain⟨P,Q,hp,hq,hQ,hu⟩:=acV (h a)
 obtain⟨R,S,hR,hS,hS',hv⟩:=acV (h b)
 have hR':φ R≠0:=hv.trans_ne (mul_ne_zero hb hS')
 refine⟨P*S,R*Q,Graph.ac2 (acg hp (hS.weaken (by decide))),
  Graph.ac2 (acg hR (hq.weaken (by decide))),by rw[map_mul];exact mul_ne_zero hR' hQ,?_⟩
 rw[map_mul,map_mul,hu,hv,hab]
 field_simp
theorem a6v(hp:aab.principal φ H)(hh:3≤H.degreeOf 3)
  {r s:Φ}(hr:r∈aPO φ)(hs:s∈aPO φ):
  (axis φ 3)^2≠r*axis φ 3+s:=by
 intro h
 obtain⟨P,Q,hp₀,hq₀,hQ,hP⟩:=a6u hr
 obtain⟨R,S,hr₀,hs₀,hS,hR⟩:=a6u hs
 let Z₃:MvPolynomial Coord E:=MvPolynomial.X 3
 let L:=Z₃^2*(Q*S)
 let U:=(P*S)*Z₃+R*Q
 have hqc:Q≠0:=fun he=>hQ (by rw[he,map_zero])
 have hsc:S≠0:=fun he=>hS (by rw[he,map_zero])
 have hl:L.degreeOf 3=2:=by
  have hZ₃:Z₃≠0:=MvPolynomial.X_ne_zero _
  unfold L
  rw[degreeOf_mul_eq (pow_ne_zero 2 hZ₃) (mul_ne_zero hqc hsc),degreeOf_mul_eq hqc hsc,
   hq₀,hs₀,degreeOf_X_self_pow]
 have hu:U.degreeOf 3≤1:=by
  refine(degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · have hv:=degreeOf_mul_le 3 P S
    have hv':=degreeOf_mul_le 3 (P*S) Z₃
    rw[show Z₃.degreeOf 3=1 from degreeOf_X_self _] at hv'
    omega
  · have:=degreeOf_mul_le 3 R Q
    omega
 have hn:L-U≠0:=by
  intro h'
  rw[sub_eq_zero.mp h'] at hl
  omega
 have he:φ (L-U)=0:=by
  simp only[L,U,Z₃,map_sub,map_add,map_mul,map_pow,hP,hR]
  unfold axis at h
  rw[h]
  ring
 obtain⟨A,hA⟩:=(hp _).mp he
 have:=degreeOf_sub_le 3 L U
 rw[hA] at hn this
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at this
 omega
section
variable{K:Type} [Field K][Algebra K Φ](L:IntermediateField K Φ)
 {r s a b:Φ}
def a6w(z x:Φ):= ∃a b:Φ,a∈L∧b∈L∧x=a*z+b
theorem a6w.inv(hz:z∉L)(hr:r∈L)(hs:s∈L)(h:z^2=r*z+s)
  (hx:a6w L z x):a6w L z x⁻¹:=by
 obtain⟨a,b,ha,hb,rfl⟩:=hx
 by_cases ha':a=0
 · subst a;exact⟨0,b⁻¹,zero_mem _,inv_mem hb,by simp⟩
 have hu:a*z+b≠0:=fun he=>
  hz (show z∈L by rw[show z= -b/a from (eq_div_iff ha').mpr
   (by linear_combination he)];exact div_mem (neg_mem hb) ha)
 let B:=a*r+b
 have hB:B∈L:=add_mem (mul_mem ha hr) hb
 have hv:B-a*z≠0:=fun he=>
  hz (show z∈L by rw[show z=B/a from (eq_div_iff ha').mpr
   (by linear_combination -he)];exact div_mem hB ha)
 let C:=b*B-a^2*s
 have hC:C∈L:=sub_mem (mul_mem hb hB) (mul_mem (pow_mem ha _) hs)
 have he:(a*z+b)*(B-a*z)=C:=by
  unfold C B
  linear_combination -a^2*h
 have hC':C≠0:=he.symm.trans_ne (mul_ne_zero hu hv)
 refine⟨-a/C,B/C,div_mem (neg_mem ha) hC,div_mem hB hC,?_⟩
 field_simp
 linear_combination -he
theorem a6x(hr:r∈L)(hs:s∈L)(h:z^2=r*z+s)
  (hy:y∈IntermediateField.adjoin K {z}):
  ∃u v:Φ,u∈L∧v∈L∧y^2=u*y+v:=by
 by_cases hz:z∈L
 · have hy':=(IntermediateField.adjoin_simple_le_iff.mpr hz) hy
   exact⟨0,y^2,zero_mem _,pow_mem hy' 2,by simp⟩
 have hh:a6w L z y:=by
  refine IntermediateField.adjoin_induction (F:=K)
   (motive:=fun a _=>a6w L z a) ?_ ?_ ?_ ?_ ?_ hy
  · rintro a rfl;exact⟨1,0,one_mem _,zero_mem _,by simp⟩
  · intro a;exact⟨0,_,zero_mem _,L.algebraMap_mem a,by simp⟩
  · rintro _ _ _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact⟨a+c,b+d,add_mem ha hc,add_mem hb hd,by ring⟩
  · exact fun _ _=>a6w.inv L hz hr hs h
  · rintro _ _ _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact⟨a*c*r+a*d+b*c,a*c*s+b*d,add_mem (add_mem (mul_mem (mul_mem ha hc) hr)
     (mul_mem ha hd)) (mul_mem hb hc),add_mem (mul_mem (mul_mem ha hc) hs) (mul_mem hb hd),
     by linear_combination a*c*h⟩
 obtain⟨a,b,ha,hb,rfl⟩:=hh
 exact⟨a*r+b+b,a^2*s-b*(a*r+b),add_mem (add_mem (mul_mem ha hr) hb) hb,
  sub_mem (mul_mem (pow_mem ha 2) hs) (mul_mem hb (add_mem (mul_mem ha hr) hb)),
  by linear_combination a^2*h⟩
end
section
local notation "K₂" => base φ 2
local notation "ι" => algebraMap K₂ Φ
theorem a6t(hp:aab.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (hh:3≤H.degreeOf 3)(hy:axis φ 3∈IntermediateField.adjoin K₂ {z}):
  ∀P Q:Polynomial K₂,P.natDegree≤2→Q.natDegree≤2 →
   Polynomial.aeval z Q≠0→axis φ 2*Polynomial.aeval z Q≠Polynomial.aeval z P:=by
 intro P Q hP hQ hd he
 have hx:Transcendental K₂ (axis φ 2):=acT (independent hp hn) 2
 have ha (R:Polynomial K₂) (hh:R.natDegree≤2):
   Polynomial.aeval z R=ι (R.coeff 0)+ι (R.coeff 1)*z+ι (R.coeff 2)*z^2:=by
  rw[Polynomial.aeval_eq_sum_range' (show R.natDegree<3 by omega)]
  simp[sum_range_succ,Algebra.smul_def]
 let T (i:ℕ):=axis φ 2*ι (Q.coeff i)-ι (P.coeff i)
 have hv (i:ℕ):T i∈aPO φ:=
  sub_mem (mul_mem (floor_le (acG φ (by decide))) ((aPO φ).algebraMap_mem _))
   ((aPO φ).algebraMap_mem _)
 have hw (i:ℕ) (hT:T i=0):ι (Q.coeff i)=0:=by
  by_contra hf
  have h:axis φ 2=ι (P.coeff i/Q.coeff i):=by
   rw[map_div₀]
   exact(eq_div_iff hf).mpr (sub_eq_zero.mp hT)
  exact hx (h.symm ▸ isAlgebraic_algebraMap (x:=P.coeff i/Q.coeff i))
 rw[ha P hP,ha Q hQ] at he
 have hj:T 0+T 1*z+T 2*z^2=0:=by unfold T;linear_combination he
 by_cases hs:T 2=0
 · by_cases ht:T 1=0
   · have h₀:T 0=0:=by simpa[hs,ht] using hj
     apply hd
     rw[ha Q hQ,hw 0 h₀,hw 1 ht,hw 2 hs]
     simp
   have hz:z∈aPO φ:=by
    rw[show z= -T 0/T 1 from (eq_div_iff ht).mpr
     (by rw[hs] at hj;linear_combination hj)]
    exact div_mem (neg_mem (hv 0)) (hv 1)
   have hu:axis φ 3∈aPO φ:=(IntermediateField.adjoin_simple_le_iff.mpr hz) hy
   exact a6v hp hh (zero_mem _) (pow_mem hu 2) (by simp)
 have hz:z^2=(-T 1/T 2)*z+(-T 0/T 2):=by
  field_simp
  linear_combination hj
 obtain⟨r,s,hr,hs,h⟩:=a6x (aPO φ) (div_mem (neg_mem (hv 1)) (hv 2))
  (div_mem (neg_mem (hv 0)) (hv 2)) hz hy
 exact a6v hp hh hr hs h
end
end a6s
end aaa.Plane
end
end
section
/-! Algebraic elements descend through the two independent rational coordinates. -/
noncomputable section
namespace aaa.Plane
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {x y z:Φ}
open Polynomial in
private theorem qsF(hz:Transcendental E z)
  (ha:y∈IntermediateField.adjoin E {z})(hy:IsAlgebraic E y):
  ∃c:E,y=algebraMap E Φ c:=by
 obtain⟨R,hR⟩:=acr hz
 obtain⟨r,s,he⟩:=(IntermediateField.mem_adjoin_simple_iff E y).mp ha
 let f:=aeval (RatFunc.X:RatFunc E) r/aeval (RatFunc.X:RatFunc E) s
 have hf:R f=y:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic E f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
private theorem qsE{s:Set Φ}
  (hz:Transcendental (IntermediateField.adjoin E s) z)
  (hy:IsAlgebraic (IntermediateField.adjoin E s) y)
  (ha:y∈IntermediateField.adjoin E (insert z s)):
  y∈IntermediateField.adjoin E s:=by
 rw[←Set.singleton_union,Set.union_comm,←IntermediateField.adjoin_adjoin_left] at ha
 obtain⟨c,hc⟩:=qsF hz ha hy
 rw[hc]
 exact c.property
open AlgebraicIndependent in
private theorem qsD{s:Set Φ}:
  z∈(matroid E Φ).closure s↔IsAlgebraic (IntermediateField.adjoin E s) z:=by
 rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
  IntermediateField.isAlgebraic_adjoin_iff]
open AlgebraicIndependent MvPolynomial in
/-- Over E(x) the first two axes are still algebraically independent.
Remove them successively from the field containing y. -/
theorem qsG(hp:aab.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) x)
  (ha:y∈IntermediateField.adjoin (base φ 2) {x})
  (hy:IsAlgebraic (IntermediateField.adjoin E {x}) y):
  y∈IntermediateField.adjoin E {x}:=by
 let M:=matroid E Φ
 let u:=axis φ 0
 let v:=axis φ 1
 have hK:base φ 2=IntermediateField.adjoin E {v,u}:=by
  have he:aCv 2=({1,0}:Set Coord):=by
   ext i
   change i≠2∧i≠3↔i=1∨i=0
   omega
  rw[base,he,Set.image_insert_eq,Set.image_singleton]
 have hi:=independent hp hn
 have hu:u∉M.closure ∅ := by
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty]
  exact fun h=>hi.transcendental 0 (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
 have hv:v∉M.closure {u}:=by
  have h:=hi.transcendental_adjoin (i:=1) (s:={0}) (by decide)
  rw[Set.image_singleton] at h
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
  exact h
 rw[hK] at ht
 have hx:x∉M.closure {v,u}:=fun h=>ht (qsD.mp h)
 have hux:u∉M.closure {x}:=by
  intro h
  have ins (q:Φ):insert q (∅ : Set Φ)={q}:=by ext;simp
  have hxu:=Matroid.mem_closure_insert (f:=x) hu (by rw[ins];exact h)
  rw[ins] at hxu
  exact hx (M.closure_subset_closure (Set.subset_insert v {u}) hxu)
 have hvx:v∉M.closure {x,u}:=fun h=>hx (Matroid.mem_closure_insert hv h)
 rw[Set.pair_comm x u] at hvx
 have hy':IsAlgebraic (IntermediateField.adjoin E {u,x}) y:=
  qsD.mp (M.closure_subset_closure (Set.subset_insert u {x})
   (qsD.mpr hy))
 change y∈(IntermediateField.adjoin (base φ 2) {x}).restrictScalars E at ha
 rw[hK,IntermediateField.adjoin_adjoin_left,Set.insert_union,Set.singleton_union] at ha
 exact qsE (z:=u) (fun h=>hux (qsD.mpr h)) hy
  (qsE (z:=v) (fun h=>hvx (qsD.mpr h)) hy' ha)
end aaa.Plane
end
end
section
noncomputable section
namespace aaa.Plane
open Polynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]{x y:Φ}
local notation "ι" => algebraMap E Φ
private theorem abT(ht:Transcendental E x)(a b c d:E)
  (he:ι a*x^3+ι b*x^2+ι c*x+ι d=0):a=0:=by
 let P:=C a*Polynomial.X^3+C b*Polynomial.X^2+C c*Polynomial.X+C d
 have hp:P=0:=by
  apply transcendental_iff_injective.mp ht
  simp only[P,map_add,map_mul,map_pow,map_zero,aeval_C,aeval_X]
  exact he
 simpa[P,coeff_C_mul,coeff_X_pow] using congrArg (fun p:Polynomial E=>p.coeff 3) hp
/-- If each of y and x+y either generates E(x) or lies in E, then y is affine in x. -/
theorem abS(ht:Transcendental E x)
  (hy:y∈IntermediateField.adjoin E {x})
  (hp:x∈IntermediateField.adjoin E {y}∨ ∃c:E,y=ι c)
  (hq:x∈IntermediateField.adjoin E {x+y}∨ ∃c:E,x+y=ι c):
  ∃a b:E,y=ι a*x+ι b:=by
 rcases hp with hp | ⟨c,hc⟩
 case inr=>exact⟨0,c,by rw[map_zero,zero_mul,zero_add,hc]⟩
 rcases hq with hq | ⟨c,hc⟩
 case inr=>exact⟨-1,c,by rw[map_neg,map_one];linear_combination hc⟩
 obtain⟨a,b,c,d,h₁,hd⟩:=abU ht hy hp
 obtain⟨e,f,g,h,h₂,hh⟩:=
  abU ht (add_mem (IntermediateField.mem_adjoin_simple_self E x) hy) hq
  -- In the cross product, only the product of both denominators with x contributes to X³.
 have hm:c*g=0:=by
  refine abT ht (c*g) (c*h+d*g+a*g-e*c)
   (d*h+a*h+b*g-e*d-f*c) (b*h-f*d) ?_
  simp only[map_mul,map_add,map_sub]
  linear_combination (ι c*x+ι d)*h₂-(ι g*x+ι h)*h₁
 rcases mul_eq_zero.mp hm with hc | hg
 · rw[hc,map_zero,zero_mul,zero_add] at h₁ hd
   refine⟨a/d,b/d,?_⟩
   rw[map_div₀,map_div₀]
   field_simp
   linear_combination h₁
 rw[hg,map_zero,zero_mul,zero_add] at h₂ hh
 refine⟨e/h-1,f/h,?_⟩
 rw[map_sub,map_one,map_div₀,map_div₀]
 field_simp
 linear_combination h₂
end aaa.Plane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Plane
open aaf Gauge abm MvPolynomial abk.Geometry abk.agR Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P Q:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ D:Derivation ℤ Φ Φ}
 {x y z:Φ}{c n m:ℕ}{b:Bool}
namespace a6s
open Module
variable{t a k l w:ℕ}{w₁:Coord→ℕ}{f h:Polynomial Φ}
local notation "K₂" => base φ 2
local notation "ι" => algebraMap E Φ
theorem u8L(E:Type)[Field E][Algebra E Φ](hh:h≠0)(hf:f∈parts h)
  (hx:x∈agT E f)(n j:ℕ)(hj:j≤n*agW h f):
  h.leadingCoeff^n*x^j∈aNp E h^n:=by
 unfold abm.aNp
 rw[mul_pow,←prod_pow]
 refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _) ?_
 rw[←Finset.prod_erase_mul _ _ hf]
 have he:(1:Φ)∈ ∏g∈(parts h).erase f,(agT E g^agW h g)^n:=by
  refine aNc fun g hg=> ?_
  have hm:=aM2 E (good hh (mem_of_mem_erase hg)).2.1
  simpa using Submodule.pow_mem_pow _ (Submodule.pow_mem_pow _ hm (agW h g)) n
 have ht:x^j∈ (agT E f^agW h f)^n:=by
  rw[←pow_mul,mul_comm (agW h f)]
  exact aM5 (aM2 E (good hh hf).2.1) hj
   (Submodule.pow_mem_pow _ hx j)
 simpa only[one_mul] using Submodule.mul_mem_mul he ht
theorem u8N(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:agT E h≤ag9 φ w₁ w₁ t t)(hx:x∈agT E f):
  aOL φ w₁ x (agW h f) t:=by
 obtain⟨y,c,hy,hs⟩:=aOO hφ hh hp
 refine⟨c,fun n=>⟨y*h.leadingCoeff^n,mul_ne_zero hy
  (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh)),fun j hj=> ?_⟩⟩
 rw[mul_assoc]
 exact hs n _ (u8L E hh hf hx n j hj)
theorem u8O(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:h∈aab.afq φ l a w n)(hx:x∈agT E f):
  aOL φ (fun _=>1) x (agW h f) a:=by
 apply u8N hφ hh hf _ hx
 refine agU.mpr fun j=> ?_
 obtain⟨P,hP,he⟩:=(aab.ag5.mp hp).2 j
 have hv:abo (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(aab.afA.mp (aab.afC.mp hP x hx)).1
 exact⟨P,hv,hv,he⟩
open Polynomial in
private theorem u8K(hz:Transcendental E z)
  (ha:y∈IntermediateField.adjoin E {z})(hy:IsAlgebraic E y):
  ∃c:E,y=algebraMap E Φ c:=by
 obtain⟨R,hR⟩:=acr hz
 obtain⟨r,s,he⟩:=(IntermediateField.mem_adjoin_simple_iff E y).mp ha
 let f:=aeval (RatFunc.X:RatFunc E) r/aeval (RatFunc.X:RatFunc E) s
 have hf:R f=y:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic E f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
structure Frame(φ:MvPolynomial Coord E →ₐ[E] Φ) (H:MvPolynomial Coord E)
  (d₀:Derivation ℤ E E)(δ:Derivation ℤ Φ Φ)(m a t:ℕ):Prop where
 hp:aab.principal φ H
 hφ:Fractions φ.toRingHom
 hn:φ (pderiv 3 H)≠0
 hd:aeO φ H d₀ δ
 abw:3≤H.degreeOf 3
 hv:H.totalDegree<2130706433
 ht:H.totalDegree*a<2130706433
 hm:0< m
 ha:0<a
 ad3:100*H.totalDegree*a*a<2130706433*m*m
 amP:aab.width H*t<12*m
structure atF(φ:MvPolynomial Coord E →ₐ[E] Φ) (δ:Derivation ℤ Φ Φ)
  (m a t:ℕ)(x:Φ):Prop where
 fixed:δ x=0
 total:aOL φ (fun _=>1) x m a
 width:aOL φ aab.scale x m t
theorem u8M(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hr:h∈aab.afq φ l a w (t+1))(hx:x∈agT E f)(hz:δ x=0):
  atF φ δ (agW h f) a t x:=
 ⟨hz,u8O hφ hh hf hr hx,u8N hφ hh hf (ag3 hr) hx⟩
theorem Frame.gdG(F:Frame φ H d₀ δ m a t)
  (hx:atF φ δ m a t x)(ht:Transcendental K₂ x)(y:Φ):
  y∈IntermediateField.adjoin K₂ {x}:=by
 obtain⟨D,hD,hfix⟩:=ae9 F.hd F.hn
 refine hD.generated F.hφ (hfix _ hx.fixed) ?_ y
 by_contra h
 have hi:LinearIndependent (IntermediateField.adjoin K₂ {x})
   (fun i:Fin 2=>if i=0 then axis φ 2 else 1):=by
  refine linearIndependent_fin2.mpr ?_
  simp only[one_ne_zero,↓reduceIte]
  refine⟨one_ne_zero,fun r hr=>h ?_⟩
  rw[←hr,Algebra.smul_def,mul_one]
  exact r.property
 have hc:Cut φ 2 aab.scale (aab.width H):=
  ag4 (by decide) (by decide) (by decide) (abk.agR.agS.mp le_rfl)
   ((F.hp H).mpr (dvd_refl _)) F.hn
 have hw:=hc.ahg F.hφ hx.width (ahd ht hi)
 change 2*m*(2*3)≤_ at hw
 rw[show 2*m*(2*3)=12*m by ring] at hw
 exact F.amP.not_ge hw
variable[CharP Φ 2130706433]
theorem Frame.aOk(F:Frame φ H d₀ δ m a t)
  (hx:atF φ δ m a t x)(ht:Transcendental K₂ x)
  (hy:atF φ δ m a t y):
  y∈IntermediateField.adjoin E {x}:=by
 apply qsG F.hp F.hn ht (F.gdG hx ht y)
 by_cases ht':IsAlgebraic K₂ y
 · exact(agV F.hp F.hφ F.hn F.hd F.hv hy.total F.hm F.ht ht' hy.fixed).tower_top (IntermediateField.adjoin E {x})
 have hg:=F.gdG hx ht
 have hnot:=a6t F.hp F.hn F.abw (hg (axis φ 3))
 have hd:=nec F.hp F.hφ F.hn F.hd hx.fixed hy.fixed ht ht'
  (hg y) (F.gdG hy ht' x) hnot F.hv hx.total F.hm F.ht
 apply u8J F.hp F.hφ F.hn F.hm F.ha hx.total hy.total F.ad3 ht
 intro i hi
 have he:1-i=if i=0 then 1 else 0:=(by decide:∀j:Coord,j<2→1-j=if j=0 then 1 else 0) i hi
 rw[he]
 exact hd i hi
theorem Frame.j99(F:Frame φ H d₀ δ m a t)
  (hx:atF φ δ m a t x)(ht:Transcendental K₂ x)
  (hy:atF φ δ m a t y):
  x∈IntermediateField.adjoin E {y}∨ ∃c:E,y=ι c:=by
 by_cases ht':IsAlgebraic K₂ y
 · exact Or.inr (u8K (ht.restrictScalars (algebraMap E K₂).injective)
    (F.aOk hx ht hy)
    (agV F.hp F.hφ F.hn F.hd F.hv hy.total F.hm F.ht ht' hy.fixed))
 exact Or.inl (F.aOk hy ht' hx)
theorem Frame.line(F:Frame φ H d₀ δ m a t)
  (hx:atF φ δ m a t x)(ht:Transcendental K₂ x)
  (hy:atF φ δ m a t y)(hs:atF φ δ m a t (x+y)):
  ∃a b:E,y=ι a*x+ι b:=
 abS (ht.restrictScalars (algebraMap E K₂).injective)
  (F.aOk hx ht hy) (F.j99 hx ht hy) (F.j99 hx ht hs)
end a6s
end aaa.Plane
end
end
