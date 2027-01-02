import ProximityPrize.SubmissionLower.HingeCrest
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section
noncomputable section
namespace aaa.bgm
section
set_option backward.isDefEq.respectTransparency false
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def tag(i:Coord):=if i=3 then 1 else 0
theorem aem(x:Shape):Finsupp.weight tag x=x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,tag]
theorem bio:F∈box k a w l↔F∈box k a w w∧abo tag l F:=by
 constructor
 · intro hF
   constructor
   · refine mem_box.mpr fun x hx=> ?_
     obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp hF x hx)
     exact entry.mpr ⟨hd,hw,by rw[ad8] at hw;omega⟩
   · intro x hx
     rw[aem]
     exact(entry.mp (mem_box.mp hF x hx)).2.2
 · rintro ⟨hf,hg⟩
   refine mem_box.mpr fun x hx=> ?_
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp hf x hx)
   exact entry.mpr ⟨hd,hw,by rw[←aem];exact hg x hx⟩
theorem bl6{g:ahI k →ₐ[Polynomial k] ahI k}
  (hg:adI.Stable g)(hF:F∈box k a w l):g F∈box k a w l:=by
 rw[bio] at hF ⊢
 refine⟨hg.aF8 hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ abo.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[aem]
   rw[ad8] at hw
   rw[adW] at hd
   by_cases hi:i=3
   · rw[tag,if_pos hi];omega
   have hi':i.val≤2:=(by decide:∀j:Fin 4,j≠3→j.val≤2) i hi
   rw[tag,if_neg hi]
   omega
theorem product(hF:F∈box k a w l)(hG:G∈box k b u z):
  F*G∈box k (a+b) (w+u) (l+z):=by
 rw[bio] at hF hG ⊢
 exact⟨aGs hF.1 hG.1,hF.2.mul hG.2⟩
theorem fxQ{g:Shape→ℕ}(hf:F∈aG5 k (adI.entries a w l) g):
  F∈box k a w l:=
 mem_box.mpr fun x hx=>(aG7.mp hf x hx).1
theorem bld{g:Shape→ℕ}(hf:F∈aG5 k (adI.entries a w l) g):
  F∈aG5 k (adI.entries a w w) g:=
 aG7.mpr fun x hx=>⟨mem_box.mp (bio.mp (fxQ hf)).1 _ hx,(aG7.mp hf _ hx).2⟩
theorem fxM(α β:k)(s₀:aHB k)(hF:F∈box k a w l):
  normalized α β s₀ F∈box k a w l:=
 bl6 (g:=aH2 α 0) (aH5 α 0)
  (bl6 (g:=recover β s₀.A s₀.B) (aIS β s₀.A s₀.B) hF)
end
section
set_option backward.isDefEq.respectTransparency false
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev fxF(k:Type) [Field k] (a w z m:ℕ):=
 aG5 k (adI.entries a w z) ord×aG5 k (adI.entries a w z) (adu m)
def fxO(α β:k)(s₀:aHB k)(a w z m:ℕ):
  fxF k a w z m →ₗ[k] ahI k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,aGd,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]
theorem fxP(α β:k)(s₀:aHB k)(v:fxF k a w z m):
  fxO α β s₀ a w z m v=v.1.val+normalized α β s₀ v.2.val:=rfl
theorem fxN(k:Type)[Field k](z:ℕ)(hm:a+2*w≤ m):
  finrank k (fxF k a w z m)=aFJ a w z 1 m:=by
 letI:Module.Free k (aG5 k (adI.entries a w z) ord):=Module.Free.of_divisionRing k (aG5 k (adI.entries a w z) ord)
 letI:Module.Free k (aG5 k (adI.entries a w z) (adu m)):=Module.Free.of_divisionRing k (aG5 k (adI.entries a w z) (adu m))
 unfold fxF
 rw[Module.finrank_prod,aG6,aG6,←sum_add_distrib,aFJ]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=entry.mp hx
 unfold adI.adu;rw[one_mul]
 omega
theorem fxI[CharP k 2130706433](α β:k)(z:ℕ)(hm:a+2*w≤ m):
  aFJ a w z 1 m≤finrank k (aGW α β a w z m):=by
 obtain⟨s₀⟩:=aI0 k
 let f:=(aFD α β m).comp (fxO α β s₀ a w z m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:fxO α β s₀ a w z m v∈LinearMap.ker (aFD α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=aIy s₀ hm (bld v.1.property) (bld v.2.property) (aFE.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤aGW α β a w z m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨fxO α β s₀ a w z m v,Submodule.add_mem _ (fxQ v.1.property)
   (fxM _ _ _ (fxQ v.2.property)),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,fxN k z hm] at h
 exact h
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def biy(a w z n:ℕ):=
 a+2*w≤n∧cost a w z n≤aFJ a w z 1 n
def blW(α:k)(a w z m:ℕ)(j: ↥(aef a w z m)):=
 col α m j.val.1 j.val.2
theorem fxL(hm:m≤n)(w z:ℕ)(x:Shape):ajE w z m x≤ajE w z n x:=
 Nat.sub_le_sub_right hm _
variable[CharP k 2130706433]
theorem biy.full(h:biy a w z n)(α β:k):
  aGW α β a w z n=adI.ahE α a w z n:=
 Submodule.eq_of_le_of_finrank_le (adI.upper ..)
  ((adI.aG4 ..).trans (h.2.trans (fxI α β z h.1)))
theorem biy.free(h:biy a w z n)(α:k):
  LinearIndependent k (blW α a w z n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(aef a w z n)≤finrank k (adI.ahE α a w z n)
 rw[Fintype.card_coe,aFC,←h.full α α]
 exact h.2.trans (fxI α α z h.1)
theorem biy.smaller(h:biy a w z n)(hm:m≤n)(α β:k):
  aGW α β a w z m=adI.ahE α a w z m:=by
 apply le_antisymm (adI.upper ..)
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,hi⟩:=mem_sigma.mp j.property
 have hc:=aFH hx ((mem_range.mp hi).trans_le (fxL hm _ _ _)) α
 rw[←h.full α β] at hc
 obtain⟨F,hF,he⟩:=hc
 exact⟨F,hF,aII hm he⟩
def fxJ(a w z:ℕ)(hm:m≤n)(j: ↥(aef a w z m)):
  ↥(aef a w z n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<ajE w z n j.val.1
  unfold ajE asd.fee at hh ⊢
  omega⟩
theorem fxH(a w z:ℕ)(hm:m≤n):
  Function.Injective (fxJ a w z hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl
theorem fxG(α:k)(hm:m≤n)(j: ↥(aef a w z m)):
  blW α a w z n (fxJ a w z hm j) =
   project α n (aGg α^(n-m)*aHO α j.val.1 j.val.2):=by
 rw[←aHP]
 rfl
theorem fxK(hm:m≤n)(c: ↥(aef a w z m)→k)
  (hc: ∑j,c j•blW α a w z m j=0):
  ∑j,c j•blW α a w z n (fxJ a w z hm j)=0:=by
 let u (j: ↥(aef a w z m)):=aHO α j.val.1 j.val.2
 have h₀:=(aIH α m c u).mp hc
 simp_rw [fxG]
 apply(aIH α n c (fun j=>aGg α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=aGg α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh
theorem biy.independent(h:biy a w z n)(hm:m≤n)(α:k):
  LinearIndependent k (blW α a w z m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((h.free α).comp _ (fxH a w z hm)) c (fxK hm c hc)
theorem biy.rank(h:biy a w z n)(hm:m≤n)(α β:k):
  finrank k (aGW α β a w z m)=cost a w z m:=by
 rw[h.smaller hm]
 have he:=finrank_span_eq_card (h.independent hm α)
 rw[Fintype.card_coe,aFC] at he
 exact he
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def bmO(H:ahI k)(α β:k)(a w z m:ℕ):Submodule k (Image α m):=
 (box k a w z).map ((aFD α β m).comp (LinearMap.mulLeft k H))
def bmI(H:ahI k)(α β:k)(a w z m:ℕ):=
 (bmO H α β a w z m).mkQ.comp (aFD α β m)
theorem bmQ(hb:H∈box k b u 2)(ha:b≤a)(hw:u≤w)(hz:2≤z):
  bmO H α β (a-b) (w-u) (z-2) m≤aGW α β a w z m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz] at hg
theorem bmK:bmI H α β a w z m F=0↔
  ∃G∈box k a w z,aGg α^m∣aHn α β (F-H*G):=by
 rw[bmI,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←aHM,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←aHM,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem bmP(hp:ajj α β H j)(a w z m:ℕ):
  finrank k (bmO H α β a w z m)=finrank k (aGW α β a w z (m-j)):=by
 apply aIX
 intro F
 change aFD α β m (H*F)=0↔aFD α β (m-j) F=0
 rw[aHM,aHM,hp.cancel]
theorem bmJ[CharP k 2130706433](hb:H∈box k b u 2)(ha:b≤a)
  (hw:u≤w)(hz:2≤z)(hp:ajj α β H j)(hB:biy (a-b) (w-u) (z-2) n)(hm:m-j≤n)
  (P:Submodule k (ahI k))(hP:P≤box k a w z):
  finrank k (P.map (bmI H α β (a-b) (w-u) (z-2) m))+cost (a-b) (w-u) (z-2) (m-j)
   ≤ cost a w z m:=by
 let f:=aFD α β m
 let V:=bmO H α β (a-b) (w-u) (z-2) m
 have hl:V≤(box k a w z).map f:=bmQ hb ha hw hz
 have h₁:Module.Finite k ((box k a w z).map f):=aF4
 have hg:=aHY _ f _ hl
 rw[show finrank k V=cost (a-b) (w-u) (z-2) (m-j) from
  (bmP hp _ _ _ m).trans (hB.rank hm α β)] at hg
 have h₂:Module.Finite k ((box k a w z).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (aHs ..)
end
end
end aaa.bgm
end
end
section
noncomputable section
namespace aaa.aag
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
def tag(i:Coord):ℕ:=if i=2∨i=3 then 1 else 0
theorem aem(x:Shape):Finsupp.weight tag x=x 2+x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[smul_eq_mul,tag,Fin.sum_univ_succ]
def cell(k:Type)[Field k](a w z q₀:ℕ):Submodule k (ahI k):=
 (restrictSupport (Polynomial k) (↑(bgQ.ayn a w z q₀):Set Shape)).restrictScalars k
theorem bk3:F∈cell k a w z q₀↔ ∀x∈F.support,x∈bgQ.ayn a w z q₀:=
 mem_restrictSupport_iff (Polynomial k)
theorem bio:F∈cell k a w z q₀↔F∈box k a w z∧abo tag q₀ F:=by
 constructor
 · intro hf
   constructor
   · exact mem_box.mpr fun x hx=>(Finset.mem_filter.mp (bk3.mp hf x hx)).1
   intro x hx
   rw[aem]
   exact(Finset.mem_filter.mp (bk3.mp hf x hx)).2
 · rintro ⟨hf,hg⟩
   exact bk3.mpr fun x hx=>Finset.mem_filter.mpr ⟨mem_box.mp hf x hx,
    by rw[←aem];exact hg x hx⟩
theorem bl6{g:ahI k →ₐ[Polynomial k] ahI k}
  (hg:adI.Stable g)(hF:F∈cell k a w z q₀):g F∈cell k a w z q₀:=by
 rw[bio] at hF ⊢
 refine⟨bgm.bl6 hg hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ abo.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[aem]
   rw[ad8] at hw
   rw[adW] at hd
   by_cases hi:i=2∨i=3
   · rw[tag,if_pos hi];omega
   have hi':i.val≤1:=(by decide:∀j:Fin 4, ¬(j=2∨j=3)→j.val≤1) i hi
   rw[tag,if_neg hi];omega
theorem product(hF:F∈cell k a w z q₀)(hG:G∈cell k b u l r₀):
  F*G∈cell k (a+b) (w+u) (z+l) (q₀+r₀):=by
 rw[bio] at hF hG ⊢
 exact⟨bgm.product hF.1 hG.1,hF.2.mul hG.2⟩
theorem fxQ{g:Shape→ℕ}(hf:F∈aG5 k (bgQ.ayn a w z q₀) g):
  F∈cell k a w z q₀:=
 bk3.mpr fun x hx=>(aG7.mp hf x hx).1
theorem bld{g:Shape→ℕ}(hf:F∈aG5 k (bgQ.ayn a w z q₀) g):
  F∈aG5 k (adI.entries a w w) g:=
 bgm.bld (aG7.mpr fun x hx=>
  ⟨mem_box.mp (bio.mp (fxQ hf)).1 _ hx,(aG7.mp hf _ hx).2⟩)
theorem fxM(α β:k)(s₀:aHB k)(hF:F∈cell k a w z q₀):
  normalized α β s₀ F∈cell k a w z q₀:=
 bl6 (g:=aH2 α 0) (aH5 α 0)
  (bl6 (g:=recover β s₀.A s₀.B) (aIS β s₀.A s₀.B) hF)
end aaa.aag
end
end
section
section DoubleUpper
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
def marks(a w l q₀ m:ℕ):=
 (bgQ.ayn a w l q₀).sigma (fun x=>range (bgQ.charge w l q₀ m x))
def aas(a w l q₀ m:ℕ):=
 ∑x∈bgQ.ayn a w l q₀,bgQ.charge w l q₀ m x
theorem fR7(a w l q₀ m:ℕ):(marks a w l q₀ m).card=aas a w l q₀ m:=by
 simp[marks,card_sigma,aas]
def targets(α:k)(a w l q₀ m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(marks a w l q₀ m)=>col α m j.val.1 j.val.2)
instance fSb:Module.Finite k (targets α a w l q₀ m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem fSa(α:k)(a w l q₀ m:ℕ):
  finrank k (targets α a w l q₀ m)≤aas a w l q₀ m:=by
 rw[targets,←fR7,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem fR8(hx:x∈bgQ.ayn a w l q₀)(hi:i<bgQ.charge w l q₀ m x)(α:k):
  col α m x i∈targets α a w l q₀ m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem fR9(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀):project α m ((aHr α).raw h a b c d)∈targets α n w l q₀ m:=by
 let q:=a+b+c+d
 let U:=(targets α n w l q₀ m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 have hz:∀v,(aHr α).t^m∣v→v∈V:=by
  intro v hv
  change project α m (homogeneousComponent q v)∈targets α n w l q₀ m
  have hh:project α m (homogeneousComponent q v)=0:=by
   rw[aGV]
   change aGg α^m∣v at hv
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hv ⊢
   intro i
   rw[coeff_homogeneousComponent]
   split
   · exact hv i
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→d≤l→c+d≤q₀→h<asd.bg6.fee w l q₀ m a b c d →
   (aHr α).raw h a b c d∈V:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q ((aHr α).raw h a b c d))∈targets α n w l q₀ m
  rw[homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    exact fR8 (x:=vec a b c d) (bgQ.inside.mpr
     ⟨by rw[adW];exact he ▸ ha,by rw[ad8];exact hw,hd,hc⟩) hh α
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.bg6.reduce (h:=h) (a:=a) (adO α) hz hs hw hd hc
 change project α m (homogeneousComponent q ((aHr α).raw h a b c d))∈targets α n w l q₀ m at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α n w l q₀ m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (fR9 α h m ha hw hd hc)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem times(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α n w l q₀ m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hd hc
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem fSc(α β:k)(m:ℕ)(hx:x∈bgQ.ayn a w l q₀)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α a w l q₀ m:=by
 obtain⟨ha,hw,hl,hc⟩:=bgQ.inside.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val,
  Matrix.head_cons,Matrix.tail_cons]
 have ht:=times α β m ha hw hl hc (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def area(α β:k)(a w l q₀ m:ℕ):Submodule k (Image α m):=
 (cell k a w l q₀).map (aFD α β m)
theorem blV(α β:k)(a w l q₀ m:ℕ):
  area α β a w l q₀ m≤targets α a w l q₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>fSc α β m (bk3.mp hF x hx) _
instance bmF:Module.Finite k (area α β a w l q₀ m):=
 Module.Finite.of_injective (Submodule.inclusion (blV ..))
  (Submodule.inclusion_injective _)
theorem bmE(α β:k)(a w l q₀ m:ℕ):
  finrank k (area α β a w l q₀ m)≤aas a w l q₀ m:=
 (Submodule.finrank_mono (blV ..)).trans (fSa ..)
end aaa.aag
end
end
end DoubleUpper
section DoubleRank
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aag
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open bgQ (ayn inside charge space)
abbrev fxF(k:Type) [Field k] (a w z q₀ m:ℕ):=
 aG5 k (bgQ.ayn a w z q₀) ord×aG5 k (bgQ.ayn a w z q₀) (adu m)
def fxO(α β:k)(s₀:aHB k)(a w z q₀ m:ℕ):
  fxF k a w z q₀ m →ₗ[k] ahI k where
 toFun v:=v.1.val+normalized α β s₀ v.2.val
 map_add' x y:=by
  simp only[Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,add_add_add_comm]
 map_smul' c x:=by
  simp only[Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,aGd,
   map_mul,algHom_C,algebraMap_eq,RingHom.id_apply,mul_add]
theorem fxP(α β:k)(s₀:aHB k)(v:fxF k a w z q₀ m):
  fxO α β s₀ a w z q₀ m v=v.1.val+normalized α β s₀ v.2.val:=rfl
theorem fxN(k:Type)[Field k](z q₀:ℕ)(hm:a+2*w≤ m):
  finrank k (fxF k a w z q₀ m)=bgQ.space a w z q₀ 1 m:=by
 letI:Module.Free k (aG5 k (bgQ.ayn a w z q₀) ord):=Module.Free.of_divisionRing k (aG5 k (bgQ.ayn a w z q₀) ord)
 letI:Module.Free k (aG5 k (bgQ.ayn a w z q₀) (adu m)):=Module.Free.of_divisionRing k (aG5 k (bgQ.ayn a w z q₀) (adu m))
 unfold fxF
 rw[Module.finrank_prod,aG6,aG6,←sum_add_distrib,bgQ.space]
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨hd,hi,_⟩:=bgQ.inside.mp hx
 unfold adI.adu;rw[one_mul]
 omega
theorem fxI[CharP k 2130706433](α β:k)(z q₀:ℕ)(hm:a+2*w≤ m):
  bgQ.space a w z q₀ 1 m≤finrank k (area α β a w z q₀ m):=by
 obtain⟨s₀⟩:=aI0 k
 let f:=(aFD α β m).comp (fxO α β s₀ a w z q₀ m)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro v h
  have h₁:fxO α β s₀ a w z q₀ m v∈LinearMap.ker (aFD α β m):=
   LinearMap.mem_ker.mpr h
  obtain⟨he,hg⟩:=aIy s₀ hm (bld v.1.property) (bld v.2.property) (aFE.mp h₁)
  exact Prod.ext (Subtype.ext he) (Subtype.ext hg)
 have hs:LinearMap.range f≤area α β a w z q₀ m:=by
  rintro _ ⟨v,rfl⟩
  exact⟨fxO α β s₀ a w z q₀ m v,Submodule.add_mem _ (fxQ v.1.property)
   (fxM _ _ _ (fxQ v.2.property)),rfl⟩
 have h:=Submodule.finrank_mono hs
 rw[LinearMap.finrank_range_of_inj hf,fxN k z q₀ hm] at h
 exact h
def biy(a w z q₀ n:ℕ):=
 a+2*w≤n∧aas a w z q₀ n≤bgQ.space a w z q₀ 1 n
def blW(α:k)(a w z q₀ m:ℕ)(j: ↥(marks a w z q₀ m)):=
 col α m j.val.1 j.val.2
theorem fxL(hm:m≤n)(w z q₀:ℕ)(x:Shape):bgQ.charge w z q₀ m x≤bgQ.charge w z q₀ n x:=
 Nat.sub_le_sub_right hm _
variable[CharP k 2130706433]
theorem biy.full(h:biy a w z q₀ n)(α β:k):
  area α β a w z q₀ n=targets α a w z q₀ n:=
 Submodule.eq_of_le_of_finrank_le (blV ..)
  ((fSa ..).trans (h.2.trans (fxI α β z q₀ h.1)))
theorem biy.free(h:biy a w z q₀ n)(α:k):
  LinearIndependent k (blW α a w z q₀ n):=by
 apply linearIndependent_iff_card_le_finrank_span.mpr
 change Fintype.card ↥(marks a w z q₀ n)≤finrank k (targets α a w z q₀ n)
 rw[Fintype.card_coe,fR7,←h.full α α]
 exact h.2.trans (fxI α α z q₀ h.1)
theorem biy.smaller(h:biy a w z q₀ n)(hm:m≤n)(α β:k):
  area α β a w z q₀ m=targets α a w z q₀ m:=by
 apply le_antisymm (blV ..)
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,hi⟩:=mem_sigma.mp j.property
 have hc:=fR8 hx ((mem_range.mp hi).trans_le (fxL hm _ _ _ _)) α
 rw[←h.full α β] at hc
 obtain⟨F,hF,he⟩:=hc
 exact⟨F,hF,aII hm he⟩
def fxJ(a w z q₀:ℕ)(hm:m≤n)(j: ↥(marks a w z q₀ m)):
  ↥(marks a w z q₀ n):=
 ⟨⟨j.val.1,n-m+j.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.property
  refine mem_sigma.mpr ⟨hx,mem_range.mpr ?_⟩
  have hh:=mem_range.mp hi
  change n-m+j.val.2<bgQ.charge w z q₀ n j.val.1
  unfold bgQ.charge asd.bg6.fee at hh ⊢
  omega⟩
theorem fxH(a w z q₀:ℕ)(hm:m≤n):
  Function.Injective (fxJ a w z q₀ hm):=by
 rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
 have hx:x=y:=congrArg (fun j=>j.val.1) he
 have hy:n-m+i=n-m+j:=congrArg (fun j=>j.val.2) he
 subst y
 obtain rfl:=Nat.add_left_cancel hy
 rfl
theorem fxG(α:k)(hm:m≤n)(j: ↥(marks a w z q₀ m)):
  blW α a w z q₀ n (fxJ a w z q₀ hm j) =
   project α n (aGg α^(n-m)*aHO α j.val.1 j.val.2):=by
 rw[←aHP]
 rfl
theorem fxK(hm:m≤n)(c: ↥(marks a w z q₀ m)→k)
  (hc: ∑j,c j•blW α a w z q₀ m j=0):
  ∑j,c j•blW α a w z q₀ n (fxJ a w z q₀ hm j)=0:=by
 let u (j: ↥(marks a w z q₀ m)):=aHO α j.val.1 j.val.2
 have h₀:=(aIH α m c u).mp hc
 simp_rw [fxG]
 apply(aIH α n c (fun j=>aGg α^(n-m)*u j)).mpr
 simp_rw [←mul_smul_comm,←mul_sum]
 have hh:=mul_dvd_mul (dvd_rfl (a:=aGg α^(n-m))) h₀
 rw[←pow_add,Nat.sub_add_cancel hm] at hh
 exact hh
theorem biy.independent(h:biy a w z q₀ n)(hm:m≤n)(α:k):
  LinearIndependent k (blW α a w z q₀ m):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc
 exact Fintype.linearIndependent_iff.mp
  ((h.free α).comp _ (fxH a w z q₀ hm)) c (fxK hm c hc)
theorem biy.rank(h:biy a w z q₀ n)(hm:m≤n)(α β:k):
  finrank k (area α β a w z q₀ m)=aas a w z q₀ m:=by
 rw[h.smaller hm]
 have he:=finrank_span_eq_card (h.independent hm α)
 rw[Fintype.card_coe,fR7] at he
 exact he
end aaa.aag
end
end
end DoubleRank
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- The weight of X₀ is one. The other three coordinates each have weight two.
Within degree n the new inequality forces a common factor in the translated forms. -/
def slope(i:Coord):ℕ:=if i=0 then 1 else 2
theorem aei(x:Shape):Finsupp.weight slope x=x.degree+(x 1+x 2+x 3):=by
 rw[Finsupp.weight_eq_sum,adW]
 simp[smul_eq_mul,slope,Fin.sum_univ_succ]
 ring
def offset (L n : ℕ) := 2*n-L
def tiles(a w l q₀ L:ℕ):=(bgQ.ayn a w l q₀).filter fun x=>Finsupp.weight slope x≤L
theorem afH:x∈tiles n w l q₀ L↔x.degree≤n∧ord x≤w∧x 3≤l ∧
  x 2+x 3≤q₀∧x.degree+(x 1+x 2+x 3)≤L:=by
 rw[tiles,mem_filter,bgQ.inside,aei]
 tauto
def charge(w l q₀ L m:ℕ)(x:Shape):=
 let i:=offset L x.degree
 asd.bg6.fee w l q₀ (m-i) (x 0-i) (x 1) (x 2) (x 3)
def aav(n w l q₀ L m:ℕ):= ∑x∈tiles n w l q₀ L,charge w l q₀ L m x
def keys(n w l q₀ L m:ℕ):=(tiles n w l q₀ L).sigma (fun x=>range (charge w l q₀ L m x))
theorem bfU(m:ℕ):(keys n w l q₀ L m).card=aav n w l q₀ L m:=by
 simp[keys,card_sigma,aav]
def targets(α:k)(n w l q₀ L m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys n w l q₀ L m)=>col α m j.val.1 j.val.2)
instance bfM:Module.Finite k (targets α n w l q₀ L m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bgc(α:k)(m:ℕ):
  finrank k (targets α n w l q₀ L m)≤aav n w l q₀ L m:=by
 rw[targets,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bfT(hx:x∈tiles n w l q₀ L)(hi:i<charge w l q₀ L m x)(α:k):
  col α m x i∈targets α n w l q₀ L m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(htop:a+b+c+d+(b+c+d)≤L):project α m ((aHr α).raw h a b c d)∈targets α n w l q₀ L m:=by
 let q:=a+b+c+d
 let i:=offset L q
 have hi:i≤a:=by
  unfold i offset q
  omega
 let J:=aHr α
 let U:=(targets α n w l q₀ L m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α n w l q₀ L m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[aGV]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (adO α).first _) hv
   change aGg α^m∣ _ at hh
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→d≤l→c+d≤q₀ →
   h<asd.bg6.fee w l q₀ (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α n w l q₀ L m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':i+a+b+c+d+(b+c+d)≤L:=by
       have hi':i=2*q-L:=rfl
       omega
      have hq:q≤n:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤n by omega,hw,hd,hc,he'⟩
    rw[charge,adW]
    change h<asd.bg6.fee w l q₀ (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
    rw[heq,show offset L q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.bg6.reduce (h:=h) (a:=a-i) (adO α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α n w l q₀ L m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α n w l q₀ L m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hd hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hd:d≤l)(hc:c+d≤q₀)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α n w l q₀ L m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 (L:=L) α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hd hc
  (by omega)
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles n w l q₀ L)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α n w l q₀ L m:=by
 obtain⟨ha,hw,hl,hc,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
def frame(k:Type)[Field k](a w z q₀ L:ℕ):Submodule k (ahI k):=
 (restrictSupport (Polynomial k) (↑(tiles a w z q₀ L):Set Shape)).restrictScalars k
theorem bk3:F∈frame k a w z q₀ L↔ ∀x∈F.support,x∈tiles a w z q₀ L:=
 mem_restrictSupport_iff (Polynomial k)
theorem bio:F∈frame k a w z q₀ L↔F∈aag.cell k a w z q₀∧abo slope L F:=by
 constructor
 · intro hf
   exact⟨aag.bk3.mpr fun x hx=>(mem_filter.mp (bk3.mp hf x hx)).1,
    fun x hx=>(mem_filter.mp (bk3.mp hf x hx)).2⟩
 · rintro ⟨hf,hg⟩
   exact bk3.mpr fun x hx=>mem_filter.mpr ⟨aag.bk3.mp hf x hx,hg x hx⟩
theorem bl6{g:ahI k →ₐ[Polynomial k] ahI k}
  (hg:adI.Stable g)(hF:F∈frame k a w z q₀ L):g F∈frame k a w z q₀ L:=by
 rw[bio] at hF ⊢
 refine⟨aag.bl6 hg hF.1,hF.2.substitute g.toRingHom (fun c=> ?_) (fun i=> ?_)⟩
 · exact(show g (cc c)=cc c from algHom_C ..).symm ▸ abo.const c
 · intro x hx
   obtain⟨hd,hw,_⟩:=entry.mp (mem_box.mp (hg i) x hx)
   rw[aei,adW,slope]
   rw[ad8] at hw
   rw[adW] at hd
   split
   · subst i
     change _≤0 at hw
     omega
   omega
theorem product(hF:F∈frame k a w z q₀ L)(hG:G∈frame k b u l r₀ s):
  F*G∈frame k (a+b) (w+u) (z+l) (q₀+r₀) (L+s):=by
 rw[bio] at hF hG ⊢
 exact⟨aag.product hF.1 hG.1,hF.2.mul hG.2⟩
def area(α β:k)(a w l q₀ L m:ℕ):Submodule k (Image α m):=
 (frame k a w l q₀ L).map (aFD α β m)
theorem blV(α β:k)(a w l q₀ L m:ℕ):
  area α β a w l q₀ L m≤targets α a w l q₀ L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (bk3.mp hF x hx) _
instance bmF:Module.Finite k (area α β a w l q₀ L m):=
 Module.Finite.of_injective (Submodule.inclusion (blV ..))
  (Submodule.inclusion_injective _)
theorem bmE(α β:k)(a w l q₀ L m:ℕ):
  finrank k (area α β a w l q₀ L m)≤aav a w l q₀ L m:=
 (Submodule.finrank_mono (blV ..)).trans (bgc ..)
end aaa.adH
end
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem bkK(f:ℕ→ℕ)(n:ℕ):
  (∑k∈range n,f k) =
   (∑k∈range ((n+1)/2),f (2*k)) + ∑k∈range (n/2),f (2*k+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih]
  rcases Nat.even_or_odd n with h|h
  · obtain⟨j,h⟩:=h
    rw[show(n+1)/2=j by omega,show n/2=j by omega,show(n+1+1)/2=j+1 by omega,
     sum_range_succ,show 2*j=n by omega,add_right_comm]
  obtain⟨j,h⟩:=h
  rw[show(n+1)/2=j+1 by omega,show n/2=j by omega,show(n+1+1)/2=j+1 by omega,
   sum_range_succ (f:=fun k=>f (2*k+1)),show 2*j+1=n by omega,add_assoc]
def chunk(f:ℕ→ℕ)(n r:ℕ):=
 ∑k∈range ((n+3-r)/4),f (4*k+r)
theorem blJ(f:ℕ→ℕ)(n:ℕ):
  (∑k∈range n,f k) =
   (chunk f n 0+chunk f n 2)+(chunk f n 1+chunk f n 3):=by
 rw[bkK f n,bkK (fun k=>f (2*k)),bkK (fun k=>f (2*k+1))]
 simp only[chunk,show((n+1)/2+1)/2=(n+3-0)/4 by omega,
  show((n+1)/2)/2=(n+3-2)/4 by omega,show(n/2+1)/2=(n+3-1)/4 by omega,
  show n/2/2=(n+3-3)/4 by omega]
 simp only[show ∀j:ℕ,2*(2*j)=4*j by intro j;omega,
  show ∀j:ℕ,2*(2*j+1)=4*j+2 by intro j;omega,add_zero,add_assoc]
/-- Sum a quadratic times a quadratic, clearing power sum denominators. -/
def bkA(a b c d e f n:ℤ):=
 60*n*a*d+30*n*(n-1)*(a*e+b*d) +
 10*n*(n-1)*(2*n-1)*(a*f+b*e+c*d) +
 15*n^2*(n-1)^2*(b*f+c*e) +
 2*n*(n-1)*(2*n-1)*(3*n^2-3*n-1)*c*f
theorem blK(a b c d e f:ℤ)(n:ℕ):
  60*(∑k∈range n,(a+b*(k:ℤ)+c*(k:ℤ)^2)*(d+e*(k:ℤ)+f*(k:ℤ)^2)) =
   bkA a b c d e f n:=by
 induction n with
 | zero=>simp[bkA]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  unfold bkA
  ring
end aaa.adH
end
end
section
section BevelRank
section
set_option backward.isDefEq.respectTransparency false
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
def bl2(β:k)(s₀:aHB k):ahI k →ₐ[Polynomial k] ahI k:=
 aeval ![xx 0-cc (Polynomial.C β),xx 1,cc s₀.A*xx 2,cc s₀.B*xx 3]
theorem bl4(β:k)(s₀:aHB k):adI.Stable (bl2 β s₀):=by
 intro i
 rw[bl2,aeval_X]
 fin_cases i
 · exact Submodule.sub_mem _ (aHt 0) (aFK _)
 · exact aHt 1
 · exact aFG _ (aHt 2)
 · exact aFG _ (aHt 3)
theorem bl3(α β:k)(s₀:aHB k)(x:Shape)(i:ℕ):
  aHn α β (bl2 β s₀ (monomial x (aGn α^i)))=aHO α x i:=by
 rw[aGq]
 simp only[bl2,map_mul,map_pow,aeval_X,algHom_C,Matrix.cons_val,aHp,aHo,
  map_sub,algebraMap_eq,aHO,aHr,Jet.raw,aGg]
 rw[show cc s₀.A*(-2*xx 1)= -xx 1 by linear_combination -(xx 1)*s₀.two,
   show cc s₀.B*(6*xx 2)=xx 2 by linear_combination (xx 2)*s₀.six]
 ring
theorem blU[CharP k 2130706433](α β:k)(a w z q₀ L m:ℕ):
  area α β a w z q₀ L m=targets α a w z q₀ L m:=by
 apply le_antisymm (blV ..)
 obtain⟨s₀⟩:=aI0 k
 apply Submodule.span_le.mpr
 rintro _ ⟨j,rfl⟩
 obtain⟨hx,_⟩:=mem_sigma.mp j.property
 refine⟨_,bl6 (bl4 β s₀) (F:=monomial j.val.1 (aGn α^j.val.2)) ?_,
  congrArg (project α m) (bl3 α β s₀ j.val.1 j.val.2)⟩
 exact bk3.mpr fun y hy=>(mem_singleton.mp (support_monomial_subset hy)).symm ▸ hx
def drop(i:ℕ)(x:Shape):=vec (x 0-i) (x 1) (x 2) (x 3)
theorem bl1(hx:x∈tiles a w z q₀ L):offset L x.degree≤x 0:=by
 have h:=(mem_filter.mp hx).2
 rw[aei,adW] at h
 rw[offset,adW]
 omega
theorem bl0(hx:i≤x 0)(hy:i≤y 0)(he:drop i x=drop i y):x=y:=by
 have h (j:Coord):=DFunLike.congr_fun he j
 have h₀:x 0-i=y 0-i:=h 0
 ext j
 fin_cases j
 · change x 0=y 0
   omega
 · exact h 1
 · exact h 2
 · exact h 3
theorem blZ(α:k)(j:ℕ)(hx:i≤x 0):
  aHO α x j=aGe α^i*aHO α (drop i x) j:=by
 change (aHr α).raw j (x 0) (x 1) (x 2) (x 3) =
  aGe α^i*(aHr α).raw j (x 0-i) (x 1) (x 2) (x 3)
 simp only[Jet.raw,aHr]
 conv=>lhs;rw[←Nat.add_sub_of_le hx,pow_add]
 ring
theorem biV(h:aGg α^m∣aGe α^i*F):aGg α^(m-i)∣F:=by
 let U:=xx 0+aGg α*xx 1+aGg α^2*xx 2+aGg α^3*xx 3
 have eu:aGe α=aGg α*U:=by unfold U aGe;ring
 have hn:¬aGg α∣U:=by
  intro hd
  have h₀:aGg α∣xx 0:=by
   have he:U=xx 0+aGg α*(xx 1+aGg α*xx 2+aGg α^2*xx 3):=by
    unfold U;ring
   rw[he] at hd
   exact(dvd_add_left (dvd_mul_right _ _)).mp hd
  have ht:=map_dvd (MvPolynomial.eval (fun _:Coord=>(1:Polynomial k))) h₀
  rw[aGg,MvPolynomial.eval_C,MvPolynomial.eval_X] at ht
  exact(Polynomial.prime_X_sub_C α).not_isUnit (isUnit_of_dvd_one ht)
 rw[eu,mul_pow,mul_assoc] at h
 exact(aIo α).pow_dvd_of_dvd_mul_left _ (fun hh=>hn ((aIo α).dvd_of_dvd_pow hh))
  (aHI h)
end aaa.adH
end
end
end BevelRank
section BevelFree
section
set_option backward.isDefEq.respectTransparency false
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
abbrev Idx(a w z q₀ L m:ℕ):= ↥(keys a w z q₀ L m)
def axa(a w z q₀ L m q:ℕ):=Finset.univ.filter fun j:Idx a w z q₀ L m=>
 q=j.val.1.degree
theorem blY(j: ↥(axa a w z q₀ L m q)):q=j.val.val.1.degree:=
 (mem_filter.mp j.property).2
theorem amB(j: ↥(axa a w z q₀ L m q)):offset L q≤j.val.val.1 0:=by
 rw[congrArg (offset L) (blY j)]
 exact bl1 (mem_sigma.mp j.val.property).1
def smaller(j: ↥(axa a w z q₀ L m q)):
  ↥(aag.marks a w z q₀ (m-offset L q)):=
 ⟨⟨drop (offset L q) j.val.val.1,j.val.val.2⟩,by
  obtain⟨hx,hi⟩:=mem_sigma.mp j.val.property
  obtain⟨ha,hw,hd,hc,_⟩:=afH.mp hx
  refine mem_sigma.mpr ⟨bgQ.inside.mpr ⟨?_,?_,hd,hc⟩,?_⟩
  · rw[adW] at ha ⊢
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) le_rfl) le_rfl) le_rfl) ha
  · rw[ad8] at hw ⊢
    exact hw
  rw[congrArg (offset L) (blY j)]
  exact hi⟩
theorem bl5:Function.Injective (smaller (a:=a) (w:=w) (z:=z) (q₀:=q₀) (L:=L) (m:=m) (q:=q)):=by
 intro i j he
 have hx:=bl0 (amB i) (amB j) (congrArg (fun u=>u.val.1) he)
 have ht:i.val.val.2=j.val.val.2:=congrArg (fun u=>u.val.2) he
 exact Subtype.ext (Subtype.ext (Sigma.ext hx (heq_of_eq ht)))
theorem blX{ι:Type} [Fintype ι](f:ι→ahI k)(d:ι→ℕ)(c:ι→k)
  (hf:∀j,IsHomogeneous (f j) (d j))(hr:aGg α^m∣ ∑j,c j•f j)(q:ℕ):
  aGg α^m∣ ∑j: ↥(univ.filter (fun j=>q=d j)),c j.val•f j.val:=by
 let B:=(homogeneousComponent (σ:=Coord) (R:=Polynomial k) q).restrictScalars k
 have he:aGg α^m∣B (∑j,c j•f j):=by
  rw[aIm] at hr ⊢
  intro x
  rw[LinearMap.restrictScalars_apply,coeff_homogeneousComponent]
  split
  · exact hr x
  exact dvd_zero _
 rw[map_sum] at he
 rw[sum_coe_sort _ (fun j=>c j•f j),sum_filter]
 refine Eq.mp (congrArg (fun v=>aGg α^m∣v) (sum_congr rfl ?_)) he
 intro i _
 rw[map_smul,LinearMap.restrictScalars_apply,homogeneousComponent_of_mem (hf i)]
 split<;>simp
variable[CharP k 2130706433]
theorem independent(h:aag.biy a w z q₀ n)(hm:m≤n)(α:k)(L:ℕ):
  LinearIndependent k (fun j:Idx a w z q₀ L m=>col α m j.val.1 j.val.2):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc j
 let f (i:Idx a w z q₀ L m):=aHO α i.val.1 i.val.2
 let d (i:Idx a w z q₀ L m):=i.val.1.degree
 have hf (i):IsHomogeneous (f i) (d i):=by
  rw[show d i=_ from adW i.val.1]
  exact aGX ..
 let q:=d j
 let I:=axa a w z q₀ L m q
 let v (i: ↥I):=aHO α (smaller i).val.1 (smaller i).val.2
 let b (i: ↥I):=c i.val
 have hs:aGg α^m∣ ∑i: ↥I,b i•f i.val:=
  blX f d c hf ((aIH α m c f).mp hc) q
 have hh (i: ↥I):f i.val=aGe α^offset L q*v i:=blZ α _ (amB i)
 simp_rw [hh,←mul_smul_comm,←mul_sum] at hs
 have h₀:aGg α^(m-offset L q)∣ ∑i,b i•v i:=biV hs
 have hl:LinearIndependent k (fun i: ↥I=>
   aag.blW α a w z q₀ (m-offset L q) (smaller i)):=
  (h.independent ((Nat.sub_le m _).trans hm) α).comp _ bl5
 exact Fintype.linearIndependent_iff.mp hl b ((aIH α _ b v).mpr h₀)
  ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
theorem rank(h:aag.biy a w z q₀ n)(hm:m≤n)(α β:k)(L:ℕ):
  finrank k (area α β a w z q₀ L m)=aav a w z q₀ L m:=by
 rw[blU]
 have he:=finrank_span_eq_card (independent h hm α L)
 rw[Fintype.card_coe,bfU] at he
 exact he
end aaa.adH
end
end
end BevelFree
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀ A:ℕ}
structure Fit(a w z p Y₀:ℕ):Prop where
 aTs:3*w≤2*a
 narrow:2*Y₀≤w
 arP:Y₀≤2*z
 pair:Y₀≤p
structure ajh(a w z p Y₀ m:ℕ):Prop extends Fit a w z p Y₀ where
 first:m+Y₀≤a
 second:m+w+3*Y₀≤a+4*p
 last:m+w+Y₀≤a+2*(z+p)
abbrev Quad:=Σ _i:ℕ,Σ _j:ℕ,Σ _d:ℕ,ℕ
/-- Consecutive shelves near the top, indexed by degree gap, excess derivative
index, final exponent and spare derivative index. -/
@[irreducible] def a6V (w Y₀:ℕ):Finset Quad:=
 (range Y₀).sigma fun i=>(range (Y₀-i)).sigma fun j=>
  (range (j/2+1)).sigma fun d=>range (w+d-2*j+1)
def point(a w i j d s:ℕ):Shape:=
 vec (a-w-i+s+j) (w+d-2*j-s) (j-2*d) d
def display(a w:ℕ)(v:Quad):=point a w v.1 v.2.1 v.2.2.1 v.2.2.2
def bny(a w:ℕ)(x:Shape):Quad:=
 ⟨a-x.degree,x 2+2*x 3,x 3,w-ord x⟩
theorem bnx:⟨i,j,d,s⟩∈a6V w Y₀↔
  i<Y₀∧j<Y₀-i∧d<j/2+1∧s<w+d-2*j+1:=by
 unfold a6V
 simp only[mem_sigma,mem_range]
theorem info(h:Fit a w z p Y₀)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  (point a w i j d s).degree=a-i∧ord (point a w i j d s)=w-s ∧
  point a w i j d s 1+point a w i j d s 2+point a w i j d s 3=w-s-j:=by
 have ha:=h.aTs
 have hw:=h.narrow
 rw[adW,ad8]
 change a-w-i+s+j+(w+d-2*j-s)+(j-2*d)+d=a-i ∧
  w+d-2*j-s+2*(j-2*d)+3*d=w-s∧w+d-2*j-s+(j-2*d)+d=w-s-j
 omega
theorem bnz(h:Fit a w z p Y₀){v:Quad}(hv:v∈a6V w Y₀):
  bny a w (display a w v)=v:=by
 rcases v with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=bnx.mp hv
 obtain⟨ha,hw,_⟩:=info h hi hj hd hs
 have h₁:=h.aTs
 have h₂:=h.narrow
 change bny a w (point a w i j d s)=_
 rw[bny,ha,hw]
 change (⟨a-(a-i),j-2*d+2*d,d,w-(w-s)⟩:Quad)=_
 rw[show a-(a-i)=i by omega,show j-2*d+2*d=j by omega,show w-(w-s)=s by omega]
theorem bgW(h:Fit a w z p Y₀):Set.InjOn (display a w) (↑(a6V w Y₀)):=by
 intro i hi j hj he
 exact(bnz h hi).symm.trans ((congrArg _ he).trans (bnz h hj))
theorem bgS(h:Fit a w z p Y₀):
  (a6V w Y₀).image (display a w)⊆bgQ.ayn a w z p:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hv,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=bnx.mp hv
 obtain⟨ha,hw,_⟩:=info h hi hj hd hs
 refine bgQ.inside.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_,?_⟩
 · change d≤z
   have:=h.arP
   omega
 · change j-2*d+d≤p
   have:=h.pair
   omega
theorem covered(h:Fit a w z p Y₀)(hx:x∈bgQ.ayn a w z p)
  (hh:a-x.degree+(x 2+2*x 3)<Y₀):x∈(a6V w Y₀).image (display a w):=by
 obtain⟨ha,hw,_⟩:=bgQ.inside.mp hx
 have h₁:=h.aTs
 have h₂:=h.narrow
 rw[ad8] at hw
 refine mem_image.mpr ⟨bny a w x,?_,?_⟩
 · rw[bny,bnx,ad8]
   omega
 simp only[bny,display,point]
 rw[adW,ad8]
 rw[adW] at ha hh
 have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
  ext t
  fin_cases t<;>rfl
 refine Eq.trans ?_ he
 congr 1<;>omega
theorem aca(h:Fit a w z p Y₀)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  point a w i j d s∈tiles a w z p (a+w-Y₀)↔Y₀-i-j≤ s:=by
 have hv:point a w i j d s∈bgQ.ayn a w z p:=
  bgS h (mem_image.mpr ⟨⟨i,j,d,s⟩,bnx.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 obtain⟨h₁,h₂,h₃⟩:=info h hi hj hd hs
 rw[tiles,mem_filter,and_iff_right hv,aei,h₁,h₃]
 have:=h.aTs
 have:=h.narrow
 omega
end aaa.adH
end
end
section
section BevelRow
section
set_option backward.isDefEq.respectTransparency false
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
/-- On the upper corner, either the third derivative capacity or the remaining
ordinary degree determines the last usable row. -/
def edge(s e:ℕ):=min (3*s) (2*s+e)
theorem bml{A B C D T U P W Z₀ J:ℕ}
  (hJ:J=C+2*D)(hS:B+2*C+3*D+s=W)
  (hA:T≤A)(hT:T≤ s)
  (hw:U+s+2*J≤W)
  (hp:U+s+4*J≤4*P)
  (hz:U+s+2*J≤2*(Z₀+P))
  (h₁:U≤3*T)(h₂:U≤2*T+(Z₀-D)):
  U≤asd.bhn A B C s (Z₀-D) (P-(C+D)):=by
 have he:U≤2*T+(P-(C+D)):=by omega
 have hf:2*(U-T)≤U+s:=by omega
 have h₃:U≤T+(P-(C+D))+min (Z₀-D) (P-(C+D)):=by omega
 have h₄:U≤ s+B:=by omega
 have h₅:4*U≤6*s+3*B:=by omega
 have h₆:3*U≤4*s+2*B:=by omega
 unfold asd.bhn asd.aaK asd.limit
 dsimp only
 repeat' first | apply le_min | rw[Nat.le_div_iff_mul_le (by decide)]
 all_goals omega
theorem bmm{A B C D T P W Z₀ J:ℕ}
  (hJ:J=C+2*D)(hS:B+2*C+3*D+s=W)
  (hA:T=min A s)
  (hw:m≤W∧(0< m→m+s+2*J≤W))
  (hp:0< m→m+s+4*J≤4*P)
  (hz:0< m→m+s+2*J≤2*(Z₀+P)):
  m-asd.bhn A B C s (Z₀-D) (P-(C+D))=m-edge T (Z₀-D):=by
 rcases Nat.eq_zero_or_pos m with he|he
 · simp[he]
 let U:=min m (edge T (Z₀-D))
 have h₁:U≤ m:=min_le_left ..
 have h₂:U≤3*T:=(min_le_right ..).trans (min_le_left ..)
 have h₃:U≤2*T+(Z₀-D):=(min_le_right ..).trans (min_le_right ..)
 have h₄:=bml (U:=U) (A:=A) (P:=P) (Z₀:=Z₀) hJ hS
  (le_trans hA.le (min_le_left ..)) (le_trans hA.le (min_le_right ..))
  (by have:=hw.2 he;omega) (by have:=hp he;omega) (by have:=hz he;omega) h₂ h₃
 have h₅:asd.bhn A B C s (Z₀-D) (P-(C+D))≤edge T (Z₀-D):=by
  let e:=min (Z₀-D) (P-(C+D))
  have he:asd.bhn A B C s (Z₀-D) (P-(C+D))≤asd.aaK A B C s e:=min_le_left ..
  have ht:asd.aaK A B C s e≤edge T e:=by
   rw[hA]
   rcases le_total A s with h|h
   · rw[min_eq_left h]
     exact min_le_left ..
   rw[min_eq_right h]
   exact(min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  refine(he.trans ht).trans ?_
  exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
 unfold U at h₄
 omega
end aaa.adH
end
end
end BevelRow
section BevelPoint
section
set_option backward.isDefEq.respectTransparency false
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
variable{Y₀:ℕ}
def aKV(a w z p Y₀ m:ℕ)(x:Shape):=
 if x∈tiles a w z p (a+w-Y₀) then charge w z p (a+w-Y₀) m x else 0
theorem bhl(ha:s≤a):
  asd.bhn a b c s e f=asd.bhn s b c s e f:=by
 unfold asd.bhn asd.aaK
 dsimp only
 have he:asd.limit b c s (min e f)≤ min (3*s) (2*s+min e f):=
  le_trans (min_le_left ..) (min_le_left ..)
 generalize asd.limit b c s (min e f)=t at *
 rw[min_eq_right (show t≤ min (3*a) (2*a+min e f) by omega),min_eq_right he,
  min_eq_right (show s+f+min e f≤a+f+min e f by omega),min_self]
theorem bgZ(h:Fit a w z p Y₀)(hx:x∈bgQ.ayn a w z p)
  (hn:x∉(a6V w Y₀).image (display a w)):
  bgQ.charge w z p m x=aKV a w z p Y₀ m x:=by
 have he:Y₀≤a-x.degree+(x 2+2*x 3):=le_of_not_gt (fun hh=>hn (covered h hx hh))
 obtain⟨ha,hw,_⟩:=bgQ.inside.mp hx
 have h₁:=h.aTs
 have h₂:=h.narrow
 have hh:=adW x
 rw[ad8] at hw
 have ht:x∈tiles a w z p (a+w-Y₀):=by
  rw[tiles,mem_filter,aei]
  exact⟨hx,by omega⟩
 by_cases ho:offset (a+w-Y₀) x.degree=0
 · simp only[aKV,if_pos ht,charge,bgQ.charge,ho,Nat.sub_zero]
 unfold offset at ho
 let t:=offset (a+w-Y₀) x.degree
 let v:=w-(x 1+2*x 2+3*x 3)
 have hv:v≤x 0-t:=by unfold v t offset;omega
 rw[aKV,if_pos ht,bgQ.charge,charge]
 dsimp only[asd.bg6.fee,asd.bg6.auT]
 rw[bhl (show v≤x 0 by omega),bhl hv]
 generalize asd.bhn v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3))=g
 have ha':t≤x 0:=by unfold t offset;omega
 change m-(x 0+_)=m-t-(x 0-t+_)
 omega
def arf(e s:ℕ):=s+edge s e
def height(a w i j m:ℕ):=m+w+i-(a+j)
theorem bmn(h:ajh a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1)
  (ht:t≤a-w-i+s+j)
  (ht':min (a-w-i+s+j-t) s=q):
  asd.bg6.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
   height a w i j m-(s+edge q (z-d)):=by
 have ha:=h.aTs
 have hw:=h.narrow
 have h₀:=h.first
 have h₁:=h.second
 have h₂:=h.last
 have hm:w+d-2*j-s+2*(j-2*d)+3*d+s=w:=by omega
 have hs':w-(w+d-2*j-s+2*(j-2*d)+3*d)=s:=by omega
 rw[asd.bg6.fee,asd.bg6.auT,hs',←Nat.sub_sub]
 rw[bmm (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
  (by omega) (by omega) (by omega)]
 unfold height
 omega
theorem bg1(h:ajh a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  bgQ.charge w z p m (point a w i j d s)=height a w i j m-arf (z-d) s:=by
 have hh:=bmn h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
 simp only[Nat.sub_zero] at hh
 exact hh
theorem take_eq(h:ajh a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  aKV a w z p Y₀ m (point a w i j d s) =
   if Y₀-i-j≤ s then height a w i j m-((Y₀-i-j)+arf (z-d) (s-(Y₀-i-j))) else 0:=by
 have ha:=h.aTs
 have hw:=h.narrow
 simp only[aKV,aca h.toFit hi hj hd hs]
 split
 next hv=>
  have hdg:=(info h.toFit hi hj hd hs).1
  let r:=offset (a+w-Y₀) (a-i)
  have hr:a-w-i+s+j-r=s-(Y₀-i-j):=by unfold r offset;omega
  rw[charge,hdg]
  have hh:=bmn h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
   (by omega)
  unfold arf
  rw[←add_assoc,Nat.add_sub_of_le hv]
  exact hh
 rfl
end aaa.adH
end
end
end BevelPoint
end
section
section BevelCount
section
set_option backward.isDefEq.respectTransparency false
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
def bgT(x:ℕ):=(x+3)/4
def bgV(x:ℕ):=(x+2)/3-(x+3)/4
def level(e s:ℕ):=s+min (3*s) (2*s+e)
def bg2(e h q:ℕ):=
 ∑r∈range q,(bgT (h-r)+bgV (h-r-4*e))
theorem bgY(e s h:ℕ):
  level e s<h↔s<bgT h+bgV (h-4*e):=by
 unfold level bgT bgV
 omega
theorem bgR(hn:h≤n)(e:ℕ):
  (∑s∈range n,if level e s<h then 1 else 0) =
   bgT h+bgV (h-4*e):=by
 have he:(range n).filter (fun s=>level e s<h) =
   range (bgT h+bgV (h-4*e)):=by
  ext s
  rw[mem_filter,mem_range,mem_range,←bgY]
  unfold level
  omega
 rw[←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]
def bg4(e q h s:ℕ):=if q≤ s then h-(q+level e (s-q)) else 0
theorem aef(hn:h≤n)(hq:q≤n)(e:ℕ):
  (∑s∈range n,bg4 e q h s)= ∑s∈range n,(h-q-level e s):=by
 conv_lhs=>rw[show n=q+(n-q) by omega,sum_range_add]
 have hz:(∑s∈range q,bg4 e q h s)=0:=by
  refine sum_eq_zero fun s hs=> ?_
  rw[bg4,if_neg (not_le.mpr (mem_range.mp hs))]
 rw[hz,zero_add]
 trans ∑s∈range (n-q),(h-q-level e s)
 · refine sum_congr rfl fun s _=> ?_
   rw[bg4,if_pos (by omega),show q+s-q=s by omega,Nat.sub_sub]
 refine sum_subset (range_mono (Nat.sub_le n q)) fun s hs ht=> ?_
 rw[mem_range] at ht
 unfold level
 omega
theorem ahY(hn:h≤n)(hq:q≤n)(e:ℕ):
  (∑s∈range n,(h-level e s)) =
   (∑s∈range n,bg4 e q h s)+bg2 e h q:=by
 have hh (s:ℕ):h-level e s=h-q-level e s +
   ∑r∈range q,if level e s<h-r then 1 else 0:=by
  have he:(range q).filter (fun r=>level e s<h-r)=range (min q (h-level e s)):=by
   ext r
   rw[mem_filter,mem_range,mem_range]
   omega
  rw[←sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]
  omega
 rw[aef hn hq]
 refine(sum_congr rfl (fun s _=>hh s)).trans ?_
 rw[sum_add_distrib,sum_comm (s:=range n) (t:=range q)]
 congr 1
 refine sum_congr rfl fun r _=>bgR (by omega) e
end aaa.adH
end
end
end BevelCount
section BevelDrop
section
set_option backward.isDefEq.respectTransparency false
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
variable{Y₀:ℕ}
def bg3(a w z Y₀ m:ℕ):=
 ∑i∈range Y₀, ∑j∈range (Y₀-i), ∑d∈range (j/2+1),
  bg2 (z-d) (height a w i j m) (Y₀-i-j)
theorem bg0(h:ajh a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1):
  (∑s∈range (w+d-2*j+1),bgQ.charge w z p m (point a w i j d s)) =
   (∑s∈range (w+d-2*j+1),aKV a w z p Y₀ m (point a w i j d s)) +
    bg2 (z-d) (height a w i j m) (Y₀-i-j):=by
 have hh:=h.first
 have hw:=h.narrow
 have he:=ahY (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
  (by unfold height;omega) (by omega) (z-d)
 refine(sum_congr rfl fun s hs=>bg1 h hi hj hd (mem_range.mp hs)).trans
  (he.trans (congrArg (fun n=>n+bg2 (z-d) (height a w i j m) (Y₀-i-j)) ?_))
 exact sum_congr rfl fun s hs=>(take_eq h hi hj hd (mem_range.mp hs)).symm
theorem bgX(h:ajh a w z p Y₀ m):
  (∑x∈(a6V w Y₀).image (display a w),bgQ.charge w z p m x) =
   (∑x∈(a6V w Y₀).image (display a w),aKV a w z p Y₀ m x) +
   bg3 a w z Y₀ m:=by
 rw[sum_image (bgW h.toFit),sum_image (bgW h.toFit)]
 unfold a6V bg3
 simp only[sum_sigma,display]
 rw[←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun j hj=> ?_
 rw[←sum_add_distrib]
 exact sum_congr rfl fun d hd=>bg0 h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)
/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem bgU(h:ajh a w z p Y₀ m):
  (∑x∈bgQ.ayn a w z p,bgQ.charge w z p m x) =
   aav a w z p (a+w-Y₀) m+bg3 a w z Y₀ m:=by
 have hs:tiles a w z p (a+w-Y₀)⊆bgQ.ayn a w z p:=by
  rw[tiles];exact filter_subset _ _
 have hp: ∑x∈bgQ.ayn a w z p,aKV a w z p Y₀ m x=aav a w z p (a+w-Y₀) m:=by
  rw[←sum_subset hs (f:=aKV a w z p Y₀ m) (fun x _ hx=>by rw[aKV,if_neg hx])]
  exact sum_congr rfl fun x hx=>by rw[aKV,if_pos hx]
 have hv:=bgS h.toFit
 rw[←hp,←sum_sdiff hv,←sum_sdiff hv (f:=aKV a w z p Y₀ m),bgX h,add_assoc]
 exact congrArg (fun n=>n+_) (sum_congr rfl fun x hx=>bgZ h.toFit
  (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
end aaa.adH
end
end
end BevelDrop
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀ Y₁ X₀ X₁:ℕ}
def bg9(a w Y₀ m:ℕ):= ∑i∈range Y₀, ∑j∈range (Y₀-i),
 (j/2+1) * ∑r∈range (Y₀-i-j),bgT (height a w i j m-r)
def bho(Y₀:ℕ):Finset Quad:=(range Y₀).sigma fun i=>
 (range (Y₀-i)).sigma fun j=>(range (j/2+1)).sigma fun _=>range (Y₀-i-j)
def corner(a w z m:ℕ)(v:Quad):=
 height a w v.1 v.2.1 m-v.2.2.2-4*(z-v.2.2.1)
def bhu(a w z Y₀ m:ℕ):=
 ∑v∈bho Y₀,bgV (corner a w z m v)
theorem bht(a w z Y₀ m:ℕ):
  bg3 a w z Y₀ m=bg9 a w Y₀ m+bhu a w z Y₀ m:=by
 unfold bg3 bg9 bhu bg2 bho
 simp only[sum_sigma,corner,sum_add_distrib,sum_const,card_range,smul_eq_mul]
theorem bhm:⟨i,j,d,r⟩∈bho Y₀↔
  i<Y₀∧j<Y₀-i∧d<j/2+1∧r<Y₀-i-j:=by
 simp only[bho,mem_sigma,mem_range]
theorem bhp(h:Y₀≤Y₁):bho Y₀⊆bho Y₁:=by
 rintro ⟨i,j,d,r⟩ hv
 rw[bhm] at hv ⊢
 omega
def triangle(n:ℕ):=(range n).sigma fun i=>range (n-i)
theorem bhx(n:ℕ):(triangle n).card=n*(n+1)/2:=by
 have he (n:ℕ):2*(∑i∈range n,(n-i))=n*(n+1):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have hh: ∑i∈range n,(n+1-i)= ∑i∈range n,(n-i+1):=
    sum_congr rfl fun i hi=>by have:=mem_range.mp hi;omega
   rw[sum_range_succ,hh,sum_add_distrib,sum_const,card_range,smul_eq_mul]
   rw[show n+1-n=1 by omega]
   linarith only[ih]
 simp only[triangle,card_sigma,card_range]
 have:=he n
 omega
def bg7(a w z Y₀ m:ℕ):=
 (bho Y₀).filter fun v=>0<corner a w z m v
def bhv(Y₀:ℕ)(v:Quad):(Σ _:ℕ,ℕ)×ℕ×ℕ:=
 (⟨v.2.1-2*v.2.2.1,v.2.2.2⟩,Y₀-v.1-v.2.1,v.2.2.1)
theorem bhw(Y₀:ℕ):Set.InjOn (bhv Y₀) (↑(bho Y₀)):=by
 rintro ⟨i,j,d,r⟩ h₁ ⟨i',j',d',r'⟩ h₂ he
 have hs:=bhm.mp h₁
 have ht:=bhm.mp h₂
 have hd:=congrArg (fun z=>z.2.2) he
 have hj:=congrArg (fun z=>z.1.1) he
 have hi:=congrArg (fun z=>z.2.1) he
 have hr:=congrArg (fun z=>z.1.2) he
 simp only[bhv] at hd hj hi hr
 rw[show i=i' by omega,show j=j' by omega,show d=d' by omega,show r=r' by omega]
theorem bg8(hZ:m+w+Y₀≤a+4*z+X₀):
  (bg7 a w z Y₀ m).card ≤
   ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1)):=by
 have hh:(bg7 a w z Y₀ m).image (bhv Y₀) ⊆
   triangle (X₀/2+1) ×ˢ (range (X₀+1) ×ˢ range (Y₀/2+1)):=by
  intro x hx
  obtain⟨⟨i,j,d,r⟩,hv,rfl⟩:=mem_image.mp hx
  obtain⟨hg,he⟩:=mem_filter.mp hv
  have ht:=bhm.mp hg
  simp only[corner,height] at he
  simp only[bhv,mem_product,triangle,mem_sigma,mem_range]
  omega
 have h₁:=card_le_card hh
 rw[card_image_of_injOn ((bhw Y₀).mono (show(↑(bg7 a w z Y₀ m):Set Quad)
  ⊆ ↑(bho Y₀) from fun v hv=>(mem_filter.mp hv).1)),card_product,card_product,
  card_range,card_range,bhx] at h₁
 exact h₁
end aaa.adH
end
end
section
section BevelLine
section
set_option backward.isDefEq.respectTransparency false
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
def bjU(n:ℕ):=(n/2+1)*((n+1)/2+1)
def pen(n:ℕ):=(n/4+1)*(n-2*(n/4))
theorem bjS(n:ℕ): ∑j∈range (n+1),(j/2+1)=bjU n:=by
 induction n with
 | zero=>decide
 | succ n ih=>
  rw[sum_range_succ,ih,bjU,bjU]
  rw[show(n+1+1)/2=n/2+1 by omega]
  ring
theorem bjQ(n:ℕ):pen (n+1)=pen n+bgT (n+1):=by
 unfold pen bgT
 rw[show(n+1+3)/4=n/4+1 by omega]
 by_cases he:(n+1)/4=n/4
 · rw[he,show n+1-2*(n/4)=n-2*(n/4)+1 by omega]
   ring
 rw[show(n+1)/4=n/4+1 by omega,show n+1-2*(n/4+1)=2*(n/4)+2 by omega,
  show n-2*(n/4)=2*(n/4)+3 by omega]
 ring
theorem bjM(m a n:ℕ):
  (∑i∈range n,bgT (m+i-a))+pen (m-(a+1))=pen (m+n-(a+1)):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_right_comm,ih]
  by_cases h:m+n≤a
  · rw[show m+n-(a+1)=0 by omega,show m+n-a=0 by omega,show m+(n+1)-(a+1)=0 by omega]
    decide
  rw[show m+(n+1)-(a+1)=(m+n-(a+1))+1 by omega,bjQ,
   show m+n-(a+1)+1=m+n-a by omega]
theorem collapse(f:ℕ→ℕ)(n:ℕ):
  (∑j∈range n,(j/2+1)*∑r∈range (n-j),f (j+r)) =
   ∑k∈range n,bjU k*f k:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have he (j:ℕ) (hj:j∈range n):
    (j/2+1)*∑r∈range (n+1-j),f (j+r) =
    (j/2+1)*∑r∈range (n-j),f (j+r)+(j/2+1)*f n:=by
   have:=mem_range.mp hj
   rw[show n+1-j=n-j+1 by omega,sum_range_succ,show j+(n-j)=n by omega,mul_add]
  rw[sum_range_succ,sum_range_succ,sum_congr rfl he,sum_add_distrib,ih,
   ←sum_mul,show n+1-n=1 by omega,sum_range_one,add_zero,add_assoc,
   ←add_mul,←sum_range_succ (f:=fun j=>j/2+1),bjS]
theorem bjT(f:ℕ→ℕ→ℕ)(n:ℕ):
  (∑i∈range n,∑j∈range (n-i),f i j) =
   ∑j∈range n,∑i∈range (n-j),f i j:=by
 have he (i:ℕ):(range n).filter (fun j=>i+j<n)=range (n-i):=by
  ext j
  rw[mem_filter,mem_range,mem_range]
  omega
 trans ∑i∈range n,∑j∈range n,if i+j<n then f i j else 0
 · refine sum_congr rfl fun i _=> ?_
   rw[←sum_filter,he]
 rw[sum_comm]
 refine sum_congr rfl fun j _=> ?_
 simp_rw [add_comm _ j]
 rw[←sum_filter,he]
def bjR(Y₀ v x:ℕ):= ∑j∈range Y₀,bjU j*pen (x-v*j)
theorem aij(a w Y₀ m:ℕ):
  bg9 a w Y₀ m+bjR Y₀ 1 (m+w-(a+1)) =
   bjR Y₀ 2 (m+w+Y₀-(a+1)):=by
 let f:=fun i k=>bgT (m+w+i-(a+k))
 have hx (i:ℕ):(∑j∈range (Y₀-i),(j/2+1)*
   ∑r∈range (Y₀-i-j),bgT (height a w i j m-r)) =
   ∑k∈range (Y₀-i),bjU k*f i k:=by
  rw[←collapse]
  refine sum_congr rfl fun j _=>congrArg ((j/2+1)*·) (sum_congr rfl fun r _=> ?_)
  unfold f height
  rw[Nat.sub_sub,add_assoc a]
 unfold bg9 bjR
 rw[sum_congr rfl (fun i _=>hx i),bjT (fun i k=>bjU k*f i k),←sum_add_distrib]
 refine sum_congr rfl fun k hk=> ?_
 have he:=mem_range.mp hk
 rw[←mul_sum,←mul_add]
 refine congrArg (bjU k*·) ?_
 dsimp only[f]
 rw[show m+w-(a+1)-1*k=m+w-(a+k+1) by omega,bjM,
  show m+w+(Y₀-k)-(a+k+1)=m+w+Y₀-(a+1)-2*k by omega]
end aaa.adH
end
end
end BevelLine
section BevelLoss
section
set_option backward.isDefEq.respectTransparency false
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
variable{Y₀:ℕ}
def bjA(a w Y₀:ℕ)(f:ℕ→ℕ→ℕ):=
 ∑k∈range Y₀,bjU k * ∑i∈range (Y₀-k),f (a-i) (w-k)
def bjN(f:ℕ→ℕ→ℕ)(a w z p Y₀:ℕ)(x:Shape):=
 if x∈tiles a w z p (a+w-Y₀) then 0 else f x.degree (x 1+x 2+x 3)
theorem bjP(h:Fit a w z p Y₀)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(f:ℕ→ℕ→ℕ):
  (∑s∈range (w+d-2*j+1),bjN f a w z p Y₀ (point a w i j d s)) =
   ∑s∈range (Y₀-i-j),f (a-i) (w-(j+s)):=by
 have:=h.narrow
 rw[←sum_subset (range_mono (show Y₀-i-j≤w+d-2*j+1 by omega))
  (f:=fun s=>bjN f a w z p Y₀ (point a w i j d s)) (by
   intro s hs hn
   rw[mem_range] at hn hs
   rw[bjN,if_pos ((aca h hi hj hd hs).mpr (by omega))])]
 refine sum_congr rfl fun s hs=> ?_
 rw[mem_range] at hs
 have hx:s<w+d-2*j+1:=by omega
 obtain⟨hn,_,hg⟩:=info h hi hj hd hx
 rw[bjN,if_neg (mt (aca h hi hj hd hx).mp (not_le.mpr hs)),hn,hg,
  show w-s-j=w-(j+s) by omega]
theorem bjO(h:Fit a w z p Y₀)(f:ℕ→ℕ→ℕ):
  (∑x∈(a6V w Y₀).image (display a w),bjN f a w z p Y₀ x) =
   bjA a w Y₀ f:=by
 rw[sum_image (bgW h)]
 unfold a6V bjA
 simp only[sum_sigma,display,mul_sum]
 rw[bjT (fun k i=>bjU k*f (a-i) (w-k))]
 refine sum_congr rfl fun i hi=> ?_
 rw[←collapse (fun k=>f (a-i) (w-k))]
 refine sum_congr rfl fun j hj=> ?_
 rw[sum_congr rfl (fun d hd=>bjP h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) f)]
 simp[sum_const]
theorem bjt(h:Fit a w z p Y₀)(f:ℕ→ℕ→ℕ):
  (∑x∈bgQ.ayn a w z p,f x.degree (x 1+x 2+x 3)) =
   (∑x∈tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3))+bjA a w Y₀ f:=by
 have hs:tiles a w z p (a+w-Y₀)⊆bgQ.ayn a w z p:=filter_subset _ _
 have hm: ∑x∈bgQ.ayn a w z p,bjN f a w z p Y₀ x =
   ∑x∈bgQ.ayn a w z p \ tiles a w z p (a+w-Y₀),f x.degree (x 1+x 2+x 3):=by
  rw[←sum_sdiff hs (f:=bjN f a w z p Y₀),sum_eq_zero (s:=tiles a w z p (a+w-Y₀))
   (f:=bjN f a w z p Y₀) (fun x hx=>by rw[bjN,if_pos hx]),add_zero]
  exact sum_congr rfl fun x hx=>by rw[bjN,if_neg (mem_sdiff.mp hx).2]
 rw[←sum_sdiff hs,←hm,add_comm,←bjO h]
 congr 1
 symm
 apply sum_subset (bgS h)
 intro x hx hn
 have he:Y₀≤a-x.degree+(x 2+2*x 3):=le_of_not_gt (fun hh=>hn (covered h hx hh))
 obtain⟨ha,hw,_⟩:=bgQ.inside.mp hx
 have h₁:=h.aTs
 have h₂:=h.narrow
 have hh:=adW x
 rw[ad8] at hw
 rw[bjN,if_pos (show x∈tiles a w z p (a+w-Y₀) from by
  rw[tiles,mem_filter,aei];exact⟨hx,by omega⟩)]
end aaa.adH
end
end
end BevelLoss
end
section
noncomputable section
namespace aaa.adH
set_option backward.isDefEq.respectTransparency false
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem bm8{f:ℕ→ℕ}(n l:ℕ)(he:∀k,l≤k→f k=0):
  (∑k∈range n,f k)= ∑k∈range (min n l),f k:=by
 symm
 apply sum_subset (range_mono (min_le_left ..))
 intro i hi h
 rw[mem_range] at hi h
 exact he i (by omega)
theorem bnb{k₀:ℕ}(h:v*k₀≤t/4):
  (pen (t-4*(v*k₀)):ℤ)=((t/4:ℕ)+1:ℤ)*↑(t-2*(t/4)) +
   (-↑v*(↑(t-2*(t/4))+2*((t/4:ℕ)+1:ℤ)))*(k₀:ℤ)+(2*(v:ℤ)^2)*(k₀:ℤ)^2:=by
 unfold pen
 rw[show(t-4*(v*k₀))/4=t/4-v*k₀ by omega]
 have hq:2*(v*k₀)≤t-2*(t/4):=by omega
 rw[show t-4*(v*k₀)-2*(t/4-v*k₀)=t-2*(t/4)-2*(v*k₀) by omega,
  Nat.cast_mul,Nat.cast_add,Nat.cast_sub h,Nat.cast_sub hq]
 simp only[Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
 ring
theorem bnj(r k₀:ℕ):
  (bjU (4*k₀+r):ℤ) =
   ↑(r/2+1)*↑((r+1)/2+1)+(2*(↑(r/2+1)+↑((r+1)/2+1)))*(k₀:ℤ)+4*(k₀:ℤ)^2:=by
 unfold bjU
 rw[show(4*k₀+r)/2=2*k₀+r/2 by omega,show(4*k₀+r+1)/2=2*k₀+(r+1)/2 by omega]
 push_cast
 ring
def bnc(n v x r:ℕ):=
 let t:=x-v*r
 let q:ℤ:= ↑(t/4)
 let a:ℤ:= ↑(r/2+1)
 let b:ℤ:= ↑((r+1)/2+1)
 let d:ℤ:= ↑(t-2*(t/4))
 bkA (a*b) (2*(a+b)) 4 ((q+1)*d) (-↑v*(d+2*(q+1))) (2*(v:ℤ)^2)
  (↑(min ((n+3-r)/4) (t/4/v+1)))
theorem bm7(hv:0<v)(n x r:ℕ):
  60*(chunk (fun j=>bjU j*pen (x-v*j)) n r:ℤ)=bnc n v x r:=by
 let t:=x-v*r
 have step (i:ℕ):x-v*(4*i+r)=t-4*(v*i):=by
  unfold t
  rw[Nat.sub_sub,show v*r+4*(v*i)=v*(4*i+r) by ring]
 unfold chunk
 rw[bm8 _ (t/4/v+1)]
 · unfold bnc
   dsimp only
   rw[←blK,Nat.cast_sum]
   congr 1
   refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have ht:i*v≤t/4:=(Nat.le_div_iff_mul_le hv).mp (Nat.le_of_lt_succ (lt_min_iff.mp hi).2)
   rw[mul_comm] at ht
   rw[Nat.cast_mul,bnj,step,bnb ht]
 · intro i hi
   have ht:t/4< i*v:=(Nat.div_lt_iff_lt_mul hv).mp (by omega)
   rw[mul_comm] at ht
   dsimp only
   rw[step,show t-4*(v*i)=0 by omega]
   simp[pen]
/-- In this row only the linear coefficient of the second quadratic is negative.
Separate its contribution so all operations inside a ticket reduce on natural numbers. -/
def bnf(a b c d e f n:ℕ):ℕ:=
 let s:=n*(n-1)
 let p:=s*(2*n-1)
 let g:=15*s*s
 60*n*a*d+30*s*b*d+10*p*(a*f+c*d)+g*b*f+2*p*(3*s-1)*c*f
  - e*(30*s*a+10*p*b+g*c)
theorem bng(a b c d e f n:ℕ):
  bnf a b c d e f n =
  (bkA a b c d (-(e:ℤ)) f n).toNat:=by
 have sub (x y:ℕ):x-y=((x:ℤ)-y).toNat:=by omega
 unfold bnf
 dsimp only
 rw[sub]
 congr 1
 unfold bkA
 match n with
 | 0=>simp
 | 1=>push_cast;ring
 | n+2=>
  have hp:1≤3*((n+2)*(n+2-1)):=
   Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp,Nat.cast_sub (show 1≤2*(n+2) by omega),
   Nat.cast_sub (show 1≤n+2 by omega)]
  push_cast
  ring
def bnh(n v x r:ℕ):=
 let t:=x-v*r
 let q:=t/4
 let a:=r/2+1
 let b:=(r+1)/2+1
 let d:=t-2*q
 bnf (a*b) (2*(a+b)) 4 ((q+1)*d) (v*(d+2*(q+1))) (2*v^2)
  (min ((n+3-r)/4) (q/v+1))
theorem bni(n v x r:ℕ):bnh n v x r=(bnc n v x r).toNat:=by
 unfold bnh bnc
 dsimp only
 rw[bng]
 push_cast
 rw[neg_mul]
def bm9(n v x:ℕ):=
 ((bnh n v x 0+bnh n v x 2)+(bnh n v x 1+bnh n v x 3))/60
theorem bna(hv:0<v)(n x:ℕ):bm9 n v x=bjR n v x:=by
 unfold bm9 bjR
 simp only[bni,←bm7 hv]
 rw[blJ]
 omega
def bhh(a w y m:ℕ):=
 bm9 y 2 (m+w+y-(a+1))-bm9 y 1 (m+w-(a+1))
theorem bhj(a w y m:ℕ):bhh a w y m=bg9 a w y m:=by
 rw[bhh,bna (by decide:0<2),bna (by decide:0<1),←aij,
  Nat.add_sub_cancel]
end aaa.adH
end
end
