import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.CroppedReserve
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
section BevelShadow
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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



variable{L₀ L₁ t₀:ℕ}
def shadowC(H:Form k)(α β:k)(a w z q₀ L₀ m:ℕ):Submodule k (Image α m):=
 (frame k a w z q₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC(H:Form k)(α β:k)(a w z q₀ L₀ m:ℕ):=
 (shadowC H α β a w z q₀ L₀ m).mkQ.comp (channel α β m)

theorem shadow_leC(hb:H∈frame k b u t₀ r₀ L₁)(ha:b≤a)(hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀):
  shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m≤area α β a w z q₀ L₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hg

theorem modTest_zeroC:modTestC H α β a w z q₀ L₀ m F=0↔
  ∃G∈frame k a w z q₀ L₀,lineX α^m∣tube α β (F-H*G):=by
 rw[modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩

theorem shadow_dimC(hp:Precision α β H j)(a w z q₀ L₀ m:ℕ):
  finrank k (shadowC H α β a w z q₀ L₀ m)=finrank k (area α β a w z q₀ L₀ (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC[CharP k 2130706433](hb:H∈frame k b u t₀ r₀ L₁)(ha:b≤a)
  (hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀)(hp:Precision α β H j)(hB:DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤frame k a w z q₀ L₀):
  finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m))+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j)
   ≤ bill a w z q₀ L₀ m:=by
 let f:=channel α β m
 let V:=shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m
 have hl:V≤(frame k a w z q₀ L₀).map f:=shadow_leC hb ha hw hz hr hL
 have h₁:Module.Finite k ((frame k a w z q₀ L₀).map f):=area_finite
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j) from
  (shadow_dimC hp _ _ _ _ _ m).trans (rank hB hm α β _)] at hg
 have h₂:Module.Finite k ((frame k a w z q₀ L₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (area_bound ..)


end Aster71.Bevel
end
end
end BevelShadow

section BevelReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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



variable{L₀ L₁ t₀:ℕ}
def volume(a w z q₀ L₀ d n:ℕ):=
 ∑x∈tiles a w z q₀ L₀,(n-d*x.degree)

def stock(k:Type)[Field k](a w l q₀ L₀ d n:ℕ):=
 seriesSpace k (tiles a w l q₀ L₀) (fun x=>n-d*x.degree)

instance stock_finite:Module.Finite k (stock k a w l q₀ L₀ d n):=space_finite

theorem stock_dim(k:Type)[Field k](a w l q₀ L₀ d n:ℕ):
  finrank k (stock k a w l q₀ L₀ d n)=volume a w l q₀ L₀ d n:=series_dim ..

theorem stock_mem:F∈stock k a w l q₀ L₀ d n↔
  ∀x∈F.support,x∈tiles a w l q₀ L₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[stock,series_mem]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)

theorem stock_le:stock k a w l q₀ L₀ d n≤frame k a w l q₀ L₀:=
 fun _ hF=>member.mpr fun x hx=>(stock_mem.mp hF x hx).1

theorem stock_iff(hn:0<n):
  F∈stock k a w z q₀ L₀ d n↔F∈frame k a w z q₀ L₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨stock_le h,?_⟩
   have he:altitude d F≤n-1:=by
    refine altitude_iff.mpr fun x hx=> ?_
    have:=(stock_mem.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩

variable{ι:Type}{pin msg:ι→k}

variable{μ:ι→ℕ}
structure MeterC(b u a w z q₀ L₀ t₀ r₀ L₁ m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀
 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  /-- The shadow for a given contact order may be computed in a larger frame. -/
 localFee:∀j≤b+u, ∃U,L₀≤U ∧
  bill a w z q₀ U (m-e*j)≤δ+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (m-(e+1)*j)

variable{δ:ℕ}

theorem MeterC.fee[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  ∃B,finrank k ((stock k a w z q₀ L₀ d n).map
   (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) B (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 obtain⟨U,hu,hl⟩:=h.localFee j (contact_bound hH hp.divides)
 have he:stock k a w z q₀ L₀ d n≤frame k a w z q₀ U:=by
  intro F hF
  obtain⟨hs,hx⟩:=caps.mp (stock_le hF)
  exact caps.mpr ⟨hs,WeightCap.mono hx hu⟩
 refine⟨U-L₁,?_⟩
 have hh:=modTest_boundC (H:=H) hh
  h.size h.width h.cap h.joint (h.sloped.trans hu) hp hb (show m-e*j-j≤t by omega)
  (stock k a w z q₀ L₀ d n) he
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)


section
def reserveC(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w z q₀ L₀ d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈stock k a w z q₀ L₀ d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _

theorem in_reserveC:F∈reserveC pin msg μ H a w z q₀ L₀ d n↔
  F∈stock k a w z q₀ L₀ d n∧congruent pin msg μ H F:=Iff.rfl

theorem reserve_leC:reserveC pin msg μ H a w z q₀ L₀ d n≤ stock k a w z q₀ L₀ d n:=
 fun _ hf=>hf.1

instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z q₀ L₀ d n):=
 Submodule.finiteDimensional_of_le reserve_leC

variable[Fintype ι]

theorem reserve_boundC[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n):=by
 choose B hB using fun i=>h.fee hh hH (hp i) d n
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>hB i

end


end Aster71.Bevel
end
end
end BevelReserve
end
section BevelPile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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



variable{L₀ L₁ t₀:ℕ}

open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def count(a w z q₀ L₀:ℕ):=(tiles a w z q₀ L₀).card
def shelf(k:Type)[Field k](l a w z q₀ L₀:ℕ):=Banner.palette l (frame k a w z q₀ L₀)
def stack(k:Type)[Field k](l a w z q₀ L₀ h:ℕ):=Banner.palette l (stock k a w z q₀ L₀ 0 h)

theorem in_shelf:P∈shelf k l a w z q₀ L₀↔P.natDegree≤l∧ ∀i,P.coeff i∈frame k a w z q₀ L₀:=
 mem_palette

theorem in_stack:P∈stack k l a w z q₀ L₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈stock k a w z q₀ L₀ 0 h:=
 mem_palette

theorem stack_le:stack k l a w z q₀ L₀ h≤ shelf k l a w z q₀ L₀:=palette_mono le_rfl stock_le

theorem stock_full:stock k a w z q₀ L₀ d n≤physical k a w w d n:=by
 intro F hf
 refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx=>⟨?_,(series_mem.mp hf x hx).2⟩)
 exact(mem_filter.mp (series_mem.mp hf x hx).1).1

theorem stack_full:stack k l a w z q₀ L₀ h≤ slab k l a w h:=palette_mono le_rfl stock_full

theorem shelf_full:shelf k l a w z q₀ L₀≤rack k l a w:=
 palette_mono le_rfl (fun _ hf=>(Clipped.caps.mp (DoubleCut.caps.mp (caps.mp hf).1).1).1)

instance finite_stack:Module.Finite k (stack k l a w z q₀ L₀ h):=
 Submodule.finiteDimensional_of_le stack_full

theorem stack_dim(k:Type)[Field k](l a w z q₀ L₀ h:ℕ):
  finrank k (stack k l a w z q₀ L₀ h)=(l+1)*(h*count a w z q₀ L₀):=by
 rw[stack,palette_dim,stock_dim,volume]
 simp[count,smul_eq_mul,mul_comm]

theorem cell_mono(ha:a≤b)(hs:L₀≤L₁):
  frame k a w z q₀ L₀≤frame k b w z q₀ L₁:=by
 intro F hF
 refine member.mpr fun x hx=> ?_
 have h:=member.mp hF x hx
 rw[tile] at h ⊢
 omega

theorem shelf_product(hF:F∈frame k b u r r₀ L₁)(hP:P∈shelf k l a w z q₀ L₀):
  LC F*P∈shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (L₁+L₀):=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)

theorem shelf_const(D:Polynomial k)(hP:P∈shelf k l a w z q₀ L₀):
  LC (cc D)*P∈shelf k l a w z q₀ L₀:=by
 have hc:cc D∈frame k 0 0 0 0 0:=caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩
 simpa only[zero_add] using shelf_product hc hP

theorem thin(hh:0<h):
  F∈stock k a w z q₀ L₀ 0 h↔F∈frame k a w z q₀ L₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨stock_le hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp hF x hx,by simpa using hg x⟩

theorem paint(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈frame k a w z q₀ L₀):repaint f F∈frame k a w z q₀ L₀:=by
 refine member.mpr fun x hx=>member.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[repaint_coeff f hf,notMem_support_iff.mp he,hf])

theorem divide_cell(hD:0<D.natDegree)(hF:F∈frame k a w z q₀ L₀):
  ∃G∈stock k a w z q₀ L₀ 0 D.natDegree,∃R∈frame k a w z q₀ L₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x=> ?_⟩,
  repaint (· / D) F,paint _ hq hF,?_⟩
 · rw[repaint_coeff _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm

theorem divide_shelf(hD:0<D.natDegree)(hP:P∈shelf k l a w z q₀ L₀):
  ∃Q∈stack k l a w z q₀ L₀ D.natDegree,∃S∈shelf k l a w z q₀ L₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 have hp (i:Fin (l+1)):=divide_cell hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):stock k a w z q₀ L₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):frame k a w z q₀ L₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[collect_low v hi,collect_low rows₀ hi]
   exact he ⟨i,hi⟩
 rw[collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)


end Aster71.Bevel
end
end
end BevelPile

section BevelTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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



variable{L₀ L₁ t₀:ℕ}

open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var:xx 0∈frame k 1 0 0 0 1:=by
 refine member.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[tile,ord_eq,deg_eq]
 simp[Finsupp.single_apply]

theorem raise_cell(hh:0<h)(hF:F∈stock k a w z q₀ L₀ 0 h):
  xx 0*F∈stock k (a+1) w z q₀ (L₀+1) 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product first_var hb
 rw[mul_comm]
 exact Light.mul_var hh hf _


theorem drop_cell(hh:0<h)(hF:xx 0*F∈stock k a w z q₀ L₀ 0 h):
  F∈stock k (a-1) w z q₀ (L₀-1) 0 h∧(a=0→F=0):=by
 have ht:=Banner.drop_column hh (stock_full hF)
 refine⟨stock_mem.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(stock_mem.mp hF _ hz).1
 rw[tile,deg_eq] at he
 have hx':=(phys_mem.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by rw[deg_eq];omega⟩,hx'.2⟩

theorem stock_mono(ha:a≤b)(hs:L₀≤L₁):stock k a w z q₀ L₀ 0 h≤ stock k b w z q₀ L₁ 0 h:=by
 intro F hF
 refine stock_mem.mpr fun x hx=>⟨?_,(stock_mem.mp hF x hx).2⟩
 exact member.mp (cell_mono ha hs (stock_le hF)) x hx

theorem raise_one(hh:0<h)(hP:P∈stack k l a w z q₀ L₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ (L₀+1) h:=by
 obtain⟨hd,hc⟩:=in_stack.mp hP
 refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[tangent_degree]
   omega
 rw[tangent_coeff]
 refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)

theorem drop_coeff(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ L₀ h)(i:ℕ):
  P.coeff i∈stock k (a-1) w z q₀ (L₀-1) 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 0
  rw[tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 (i+1)
  rw[tangent_coeff,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he

theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ L₀ h):
  P∈stack k (l-1) (a-1) w z q₀ (L₀-1) h∧(a=0→ P=0):=by
 refine⟨in_stack.mpr ⟨?_,fun i=>(drop_coeff hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(in_stack.mp hP).1
   rw[Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(drop_coeff hh hP i).2 ha

theorem raise_many(hh:0<h)(hP:P∈stack k l a w z q₀ L₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ (L₀+b) h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact raise_one hh ih

theorem drop_many(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ L₀ h):
  P∈stack k (l-b) (a-b) w z q₀ (L₀-b) h∧(a<b→ P=0):=by
 induction b generalizing l a L₀ with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_one hh hP
  obtain⟨hs,hz⟩:=ih hq
  simp only[Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
  exact hz (by omega)

def remainderCell(k:Type)[Field k](l a w z q₀ L₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ (L₀-b) h else ⊥

theorem remainder_eq(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  stack k l a w z q₀ L₀ D.natDegree⊓atPole D b =
   (remainderCell k l a w z q₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(residue_pole hD (stack_full hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=drop_many hD hp
   rw[remainderCell]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
 rw[remainderCell] at hP
 split at hP
 · rename_i ha
   have hh:=raise_many hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _


end Aster71.Bevel
end
end
end BevelTangent

section BevelDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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



variable{L₀ L₁ t₀:ℕ}

open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (shelf k l a w z q₀ L₀).map (testPole D b)

def topImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (stack k l a w z q₀ L₀ D.natDegree).map (testPole D b)

def endImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (shelf k l a w z q₀ L₀).map (liftPole D b)

theorem decompose(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  poleImg D l a w z q₀ L₀ b=topImg D l a w z q₀ L₀ b⊔endImg D l a w z q₀ L₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=divide_shelf hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono stack_le) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,shelf_const D hP,rfl⟩

theorem disjoint(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  Disjoint (topImg D l a w z q₀ L₀ b) (endImg D l a w z q₀ L₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[pole_eq_zero]
 apply pole_separate (Q:=Q) hD (stack_full hP)
 rw[←pole_eq_zero,map_sub,he,sub_self]

instance top_finite:Module.Finite k (topImg D l a w z q₀ L₀ b):=by
 unfold topImg
 infer_instance

def deficit(l a w z q₀ L₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ (L₀-b) else 0

theorem end_finite(hn:D≠0)(ih:Module.Finite k (poleImg D l a w z q₀ L₀ b)):
  Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=by
 have hs:= @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht

theorem end_rank(hn:D≠0)(l a w z q₀ L₀ b:ℕ):
  finrank k (endImg D l a w z q₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ L₀ b):=by
 have hs:= @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 exact hp

theorem base_rank(D:Polynomial k)(l a w z q₀ L₀:ℕ):poleImg D l a w z q₀ L₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,pole_eq_zero,pole_zero]
 exact Submodule.mem_top

theorem all_finite(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  Module.Finite k (poleImg D l a w z q₀ L₀ b):=by
 induction b with
 | zero=>rw[base_rank];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=
   end_finite hn ih
  rw[decompose hD]
  exact finite_sup (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1)) top_finite ht

theorem rank_step(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  finrank k (poleImg D l a w z q₀ L₀ (b+1))=
   finrank k (topImg D l a w z q₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ L₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=all_finite hD l a w z q₀ L₀ b
 have ht:Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=
  end_finite hn hi
 rw[decompose hD]
 have he:= @add_dim k _ _ _ _ (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1))
  top_finite ht (disjoint hD l a w z q₀ L₀ (b+1))
 rw[he]
 exact congrArg (finrank k (topImg D l a w z q₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ L₀ b)

theorem top_rank(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (topImg D l a w z q₀ L₀ b)+D.natDegree*deficit l a w z q₀ L₀ b =
   D.natDegree*((l+1)*count a w z q₀ L₀):=by
 have hr:=image_kernel (M:=Labels k) (stack k l a w z q₀ L₀ D.natDegree) (atPole D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
 rw[remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
 change finrank k (topImg D l a w z q₀ L₀ b)+finrank k (remainderCell k l a w z q₀ L₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[deficit,remainderCell]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,stack_dim];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]

theorem rank_depth(hD:0<D.natDegree)(hb:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (poleImg D l a w z q₀ L₀ b)+D.natDegree*(∑j∈range b,deficit l a w z q₀ L₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀ L₀)):=by
 induction b with
 | zero=>rw[base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   top_rank hD hb hs,ih (by omega)]
  ring


end Aster71.Bevel
end
end
end BevelDepth

section BevelExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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



variable{L₀ L₁ t₀:ℕ}

open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,x.degree
def depth(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,(x 1+x 2+x 3)
def poles(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,(x 0+1).choose 2

def raise0(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def drop0(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)

theorem grow(v:ℕ)(x:Shape):drop0 v (raise0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl

theorem shrink(h:v≤x 0):raise0 v (drop0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl

theorem add_cap(x:Shape)(v a w z p L₀:ℕ):
  raise0 v x∈tiles (a+v) w z p (L₀+v)↔x∈tiles a w z p L₀:=by
 rw[tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p ∧
  x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v)↔_
 omega

theorem deficit_sum(hj:j<l)(hs:a≤L₀)(w z p:ℕ):
  deficit l a w z p L₀ (j+1)= ∑x∈tiles a w z p L₀,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(add_cap x (j+1) _ _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change drop0 (j+1) x∈tiles (a-(j+1)) w z p (L₀-(j+1))
     rw[←add_cap _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
     exact h
   · exact fun x _=>grow _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(tiles a w z p L₀).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(tile.mp hx).1
    rw[deg_eq] at hz;omega
   rw[hg,card_empty,mul_zero]

theorem penalty_sum(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega

theorem total_loss(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  (∑j∈range b,deficit l a w z p L₀ (j+1))+poles a w z p L₀+(l+1)*depth a w z p L₀ =
  (l+1)*degree a w z p L₀:=by
 have hh:(∑j∈range b,deficit l a w z p L₀ (j+1)) =
   ∑x∈tiles a w z p L₀,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=tiles a w z p L₀)]
  exact sum_congr rfl fun j hj=>deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
 rw[hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(tile.mp hx).1
 rw[deg_eq] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];omega
 rw[←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
 ring

theorem exact_rank(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  finrank k (poleImg D l a w z p L₀ b)+D.natDegree*((l+1)*degree a w z p L₀)=
  D.natDegree*((l+1)*(b*count a w z p L₀+depth a w z p L₀)+poles a w z p L₀):=by
 rw[←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
 ring

end Aster71.Bevel
end
end
end BevelExact
