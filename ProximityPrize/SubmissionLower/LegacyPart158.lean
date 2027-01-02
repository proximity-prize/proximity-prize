-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart149
import ProximityPrize.SubmissionLower.LegacyPart150
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option autoImplicit false
section
namespace l8x
open dHs dJO
def c1:Prop:=
 ∀I:Ideal dJB,I.IsPrime→Nontrivial (dJM I) →
  IsDomain (dJM I) ∧
   ∃(f:l8E (dLu I) →ₐ[SeedField] lE4 (dLj I))
    (j:lE4 (dLj I) →ₐ[SeedField] dJM I),
    Function.Injective f∧Function.Injective j
def c2:Prop:=
 ∀I:Ideal dJB,
  ∃j:dHJ (dLj I) →ₐ[SeedField] dJN I,Function.Injective j
theorem dIQ(h1:c1)(h2:c2):dJO.c2:=
 assemble h1 mgy h2
end l8x
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1000000
namespace mk4
noncomputable section
open a6C dHs dJO ma8
open scoped Polynomial
local instance (n:ℕ) (I:Ideal (Raw n)):CommRing (Polynomial (CoordinateRing I)):=
 @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private theorem lRA{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  (x:Slice I i j):
  ∃(q:(Polynomial (CoordinateRing I))) (d:SeedField),d≠0 ∧
   x*algebraMap SeedField (Slice I i j) d=dLC I i j q:=by
 let:Algebra (MvPolynomial (Fin n) Seeds) (Over n):=MvPolynomial.algebraMvPolynomial
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨⟨g,m⟩,hgm⟩:=IsLocalization.surj
  (M:=(nonZeroDivisors Seeds).map (MvPolynomial.C (σ:=Fin n))) f
 obtain⟨d,hd,hdm⟩:=m.property
 let lift:MvPolynomial (Fin n) Seeds →+* (Polynomial (CoordinateRing I)):=
  MvPolynomial.eval₂Hom (lUU I i j) (fun k=>Polynomial.C (coord I k))
 have hcomp:(dLC I i j).comp lift =
   (Ideal.Quotient.mk (dLq I i j)).comp
    (MvPolynomial.map (algebraMap Seeds SeedField)):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lift,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
    rw[←MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
    exact RingHom.congr_fun (lU0 I i j) a
  · intro k
    simp[lift,dLC,toSlice,RingHom.comp_apply]
 refine⟨lift g,algebraMap Seeds SeedField d, ?_, ?_⟩
 · exact fun h=>mem_nonZeroDivisors_iff_ne_zero.mp hd
    (IsFractionRing.injective Seeds SeedField (h.trans (map_zero _).symm))
 · have hgm':f*MvPolynomial.C (algebraMap Seeds SeedField d) =
     MvPolynomial.map (algebraMap Seeds SeedField) g:=by
    simpa only[MvPolynomial.algebraMap_def, ←hdm,MvPolynomial.map_C] using hgm
   calc
    _=Ideal.Quotient.mk (dLq I i j)
      (f*MvPolynomial.C (algebraMap Seeds SeedField d)):=(map_mul _ _ _).symm
    _=_:=(congrArg (Ideal.Quotient.mk (dLq I i j)) hgm').trans
     (RingHom.congr_fun hcomp g).symm
private theorem mk7{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  {x:Slice I i j}{d:SeedField}(hd:d≠0)
  (h:x*algebraMap SeedField (Slice I i j) d=0):x=0:=
 ((isUnit_iff_ne_zero.mpr hd).map (algebraMap SeedField (Slice I i j))).mul_right_cancel
  (h.trans (zero_mul _).symm)
private theorem mlG{n:ℕ}(I:Ideal (Raw n))(i j:Fin n)
  [I.IsPrime][Nontrivial (Slice I i j)]:IsDomain (Slice I i j):=by
 let:NoZeroDivisors (Slice I i j):=by
  constructor
  intro x y hxy
  obtain⟨q,d,hd,hq⟩:=lRA I i j x
  obtain⟨r,e,he,hr⟩:=lRA I i j y
  let d':Slice I i j:=algebraMap SeedField (Slice I i j) d
  let e':Slice I i j:=algebraMap SeedField (Slice I i j) e
  have hqr:dLC I i j (q*r)=0:=calc
   _=dLC I i j q*dLC I i j r:=map_mul _ q r
   _=(x*d')*(y*e'):=congrArg₂ (· * ·) hq.symm hr.symm
   _=(x*y)*(d'*e'):=mul_mul_mul_comm x d' y e'
   _=0:=by rw[hxy,zero_mul]
  have hz:q*r=0:=lXe I i j (hqr.trans (map_zero _).symm)
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (mk7 I i j hd (by simpa only[h,map_zero] using hq))
  · exact Or.inr (mk7 I i j he (by simpa only[h,map_zero] using hr))
 exact NoZeroDivisors.to_isDomain _
private abbrev dIg(n:ℕ):Raw n →+* Over n:=
 MvPolynomial.map (algebraMap FX SeedField)
private abbrev contraction{n m:ℕ}(e:Fin n→Fin m)(I:Ideal (Raw m)):
  Ideal (Raw n):=
 I.comap (MvPolynomial.rename e).toRingHom
private theorem mlu{n m:ℕ}(e:Fin n→Fin m):
  ((MvPolynomial.rename e:Over n →ₐ[SeedField] Over m).toRingHom).comp
    (dIg n) =
   (dIg m).comp (MvPolynomial.rename e:Raw n →ₐ[FX] Raw m).toRingHom:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[RingHom.comp_apply]
 · intro k
   simp[RingHom.comp_apply]
private theorem mlw{n m:ℕ}(e:Fin n→Fin m)(I:Ideal (Raw m))
  (i j:Fin n):
  dLq (contraction e I) i j ≤
   (dLq I (e i) (e j)).comap (MvPolynomial.rename e:Over n →ₐ[SeedField] Over m):=by
 refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
 · intro p hp
   change (((MvPolynomial.rename e:Over n →ₐ[SeedField] Over m).toRingHom).comp
    (dIg n)) p∈dLq I (e i) (e j)
   rw[mlu]
   exact(show I.map (dIg m)≤dLq I (e i) (e j) from le_sup_left)
    (Ideal.mem_map_of_mem (dIg m) hp)
 · intro p hp
   obtain rfl:=Set.mem_singleton_iff.mp hp
   change MvPolynomial.rename e (lF8 i j)∈dLq I (e i) (e j)
   have h:MvPolynomial.rename e (lF8 i j)=lF8 (e i) (e j):=by
    simp[lF8]
   rw[h]
   exact(show Ideal.span {lF8 (e i) (e j)}≤dLq I (e i) (e j) from le_sup_right)
    (Ideal.mem_span_singleton_self _)
private def mlE{n m:ℕ}(e:Fin n→Fin m)(I:Ideal (Raw m))
  (i j:Fin n):Slice (contraction e I) i j →ₐ[SeedField] Slice I (e i) (e j):=
 Ideal.quotientMapₐ (dLq I (e i) (e j)) (MvPolynomial.rename e) (mlw e I i j)
private def mln{n m:ℕ}(e:Fin n→Fin m)(I:Ideal (Raw m)):
  CoordinateRing (contraction e I) →+* CoordinateRing I:=
 Ideal.quotientMap I (MvPolynomial.rename e).toRingHom le_rfl
private theorem mlH{n m:ℕ}(e:Fin n→Fin m)(I:Ideal (Raw m))
  (i j:Fin n):
  (mlE e I i j).toRingHom.comp (dLC (contraction e I) i j) =
   (dLC I (e i) (e j)).comp (Polynomial.mapRingHom (mln e I)):=by
 apply Polynomial.ringHom_ext
 · intro a
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
   simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,dLC,
    Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C,
    toSlice,mln,Ideal.quotientMap_mk,mlE,Ideal.quotient_map_mkₐ,
    Ideal.Quotient.mkₐ_eq_mk]
   exact congrArg (Ideal.Quotient.mk (dLq I (e i) (e j)))
    (RingHom.congr_fun (mlu e) a)
 · simp[dLC,RingHom.comp_apply]
private theorem mlF{n m:ℕ}(e:Fin n→Fin m)(I:Ideal (Raw m))
  (i j:Fin n)[I.IsPrime][Nontrivial (Slice I (e i) (e j))]:
  Function.Injective (mlE e I i j):=by
 apply(injective_iff_map_eq_zero (mlE e I i j)).mpr
 intro x hx
 obtain⟨q,d,hd,hq⟩:=lRA (contraction e I) i j x
 have hq':mlE e I i j (dLC (contraction e I) i j q)=0:=by
  rw[←hq,map_mul,hx,zero_mul]
 have hs:dLC I (e i) (e j) (Polynomial.map (mln e I) q)=0:=
  (RingHom.congr_fun (mlH e I i j) q).symm.trans hq'
 have hq0:q=0:=(Polynomial.map_eq_zero_iff
   (show Function.Injective (mln e I) from Ideal.quotientMap_injective)).mp
  ((injective_iff_map_eq_zero _).mp (lXe I (e i) (e j)) _ hs)
 exact mk7 (contraction e I) i j hd (by simpa only[hq0,map_zero] using hq)
theorem proof:l8x.c1:=by
 intro I hI hJet
 let e:Fin 2→Fin 3:=Fin.castLE (by decide)
 let t:Fin 3→Fin 4:=Fin.castLE (by decide)
 let j:dHs.lE4 (dLj I) →ₐ[SeedField] dJM I:=
  mlE t I 0 1
 have hj:Function.Injective j:= @mlF 3 4 t I 0 1 hI hJet
 have hRootPrime:(dLj I).IsPrime:=hI.comap dLk
 have hRoot:Nontrivial (lE4 (dLj I)):=by
  let:Nontrivial (dJM I):=hJet
  exact j.toRingHom.domain_nontrivial
 let f:l8x.l8E (dLu I) →ₐ[SeedField] lE4 (dLj I):=
  mlE e (dLj I) 0 1
 exact⟨@mlG 4 I 0 1 hI hJet,f,j,
  @mlF 2 3 e (dLj I) 0 1 hRootPrime hRoot,hj⟩
end
end mk4
end
section
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1000000
namespace mk5
noncomputable section
section
open a6C dHs
abbrev Raw(n:ℕ):=MvPolynomial (Fin n) FX
abbrev Integral(n:ℕ):=MvPolynomial (Fin n) Seeds
abbrev Over(n:ℕ):=MvPolynomial (Fin n) SeedField
local instance (n:ℕ) (I:Ideal (Raw n)):CommRing (Polynomial (CoordinateRing I)):=
 @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
abbrev mlp(n:ℕ):Raw n →+* Integral n:=
 MvPolynomial.map MvPolynomial.C
abbrev relation{n:ℕ} (i:Fin n):Integral n:=
 MvPolynomial.X i-MvPolynomial.C (MvPolynomial.X (1:Fin 2))
abbrev mlf{n:ℕ} (I:Ideal (Raw n)) (i:Fin n):Ideal (Integral n):=
 I.map (mlp n)⊔Ideal.span {relation i}
abbrev mlg{n:ℕ} (I:Ideal (Raw n)) (i:Fin n):=
 Integral n ⧸ mlf I i
abbrev coord{n:ℕ} (I:Ideal (Raw n)) (k:Fin n):CoordinateRing I:=
 Ideal.Quotient.mk I (MvPolynomial.X k)
def parameter{n:ℕ}(I:Ideal (Raw n))(i:Fin n):
  Seeds →+* Polynomial (CoordinateRing I):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX (CoordinateRing I)))
  ![Polynomial.X,Polynomial.C (coord I i)]
def ab6{n:ℕ}(I:Ideal (Raw n))(i:Fin n):
  Integral n →+* Polynomial (CoordinateRing I):=
 MvPolynomial.eval₂Hom (parameter I i) (fun k=>Polynomial.C (coord I k))
private theorem mlc{n:ℕ}(I:Ideal (Raw n))(i:Fin n):
  (ab6 I i).comp (mlp n)=Polynomial.C.comp (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[ab6,parameter]
   rfl
 · intro k
   simp[ab6]
private def mlo{n:ℕ}(I:Ideal (Raw n))(i:Fin n):
  CoordinateRing I →+* mlg I i:=
 Ideal.quotientMap (mlf I i) (mlp n)
  (Ideal.map_le_iff_le_comap.mp le_sup_left)
private def restore{n:ℕ}(I:Ideal (Raw n))(i:Fin n):
  Polynomial (CoordinateRing I) →+* mlg I i:=
 Polynomial.eval₂RingHom (mlo I i)
  (Ideal.Quotient.mk (mlf I i) (MvPolynomial.C (MvPolynomial.X (0:Fin 2))))
private theorem mli{n:ℕ}(I:Ideal (Raw n))(i:Fin n):
  Ideal.Quotient.mk (mlf I i) (MvPolynomial.X i) =
   Ideal.Quotient.mk (mlf I i) (MvPolynomial.C (MvPolynomial.X (1:Fin 2))):=by
 rw[Ideal.Quotient.mk_eq_mk_iff_sub_mem]
 exact(show Ideal.span {relation i}≤ mlf I i from le_sup_right)
  (Ideal.mem_span_singleton_self _)
private theorem mlv{n:ℕ}(I:Ideal (Raw n))(i:Fin n):
  (restore I i).comp (ab6 I i)=Ideal.Quotient.mk (mlf I i):=by
 apply MvPolynomial.ringHom_ext
 · intro s
   have h:(restore I i).comp (parameter I i) =
     (Ideal.Quotient.mk (mlf I i)).comp MvPolynomial.C:=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp[parameter,restore,mlo,MvPolynomial.algebraMap_eq]
    · intro k
      fin_cases k
      · simp[parameter,restore]
      · simpa[parameter,restore,mlo] using mli I i
   simpa[ab6] using RingHom.congr_fun h s
 · intro k
   simp[ab6,restore,mlo]
theorem mlm{n:ℕ}(I:Ideal (Raw n))(i:Fin n)(f:Integral n):
  f∈mlf I i↔ab6 I i f=0:=by
 constructor
 · change f∈mlf I i→f∈RingHom.ker (ab6 I i)
   apply(show mlf I i≤RingHom.ker (ab6 I i) from ?_)
   refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
   · intro p hp
     change ((ab6 I i).comp (mlp n)) p=0
     rw[mlc]
     simp[Ideal.Quotient.eq_zero_iff_mem.mpr hp]
   · rintro p (rfl:p=relation i)
     simp[ab6,parameter,RingHom.mem_ker]
 · intro h
   apply Ideal.Quotient.eq_zero_iff_mem.mp
   rw[←mlv I i]
   simp[h]
end
section
open a6C dHs dJO
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
local instance (n:ℕ) (I:Ideal (Raw n)):CommRing (Polynomial (CoordinateRing I)):=
 @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private abbrev keep:Fin 3→Fin 4:=Fin.castLE (by decide:3≤4)
private abbrev incl(R:Type)[CommRing R]:
  MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 4) R:=
 MvPolynomial.rename keep
private abbrev dIg(n:ℕ):Raw n →+* Over n:=
 MvPolynomial.map (algebraMap FX SeedField)
private abbrev localize(n:ℕ):Integral n →+* Over n:=
 algebraMap (Integral n) (Over n)
private abbrev lR8(n:ℕ):Submonoid (Integral n):=
 (nonZeroDivisors Seeds).map MvPolynomial.C
private abbrev dLq{n:ℕ}(I:Ideal (Raw n))(i:Fin n):Ideal (Over n):=
 I.map (dIg n)⊔Ideal.span {dJA i}
private theorem mll{n:ℕ}(I:Ideal (Raw n))(i:Fin n):
  (mlf I i).map (localize n)=dLq I i:=by
 rw[mlf,Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton]
 have h:(localize n).comp (mlp n)=dIg n:=by
  have hbase:(algebraMap Seeds SeedField).comp (MvPolynomial.C:FX →+* Seeds) =
    algebraMap FX SeedField:=
   (IsScalarTower.algebraMap_eq FX Seeds SeedField).symm
  apply RingHom.ext
  intro f
  change MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.map MvPolynomial.C f) =
   MvPolynomial.map (algebraMap FX SeedField) f
  rw[MvPolynomial.map_map,hbase]
 rw[h]
 have hr:localize n (relation i)=dJA i:=by
  change MvPolynomial.map (algebraMap Seeds SeedField) (relation i)=dJA i
  simp only[relation,dJA,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,dIt]
 rw[hr]
private def mlq(I:Ideal dJB):CoordinateRing (dLj I) →+* CoordinateRing I:=
 Ideal.quotientMap I dLk le_rfl
private theorem mls(I:Ideal dJB):Function.Injective (mlq I):=
 Ideal.quotientMap_injective
private theorem mlr(I:Ideal dJB)(k:Fin 3):
  mlq I (coord (dLj I) k)=coord I (keep k):=by
 simp[mlq,dLk]
private theorem mlb(I:Ideal dJB):
  (ab6 I 2).comp (incl Seeds).toRingHom =
   (Polynomial.mapRingHom (mlq I)).comp (ab6 (dLj I) 2):=by
 have hp:(Polynomial.mapRingHom (mlq I)).comp (parameter (dLj I) 2) =
   parameter I 2:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[parameter,mlq,dLk,MvPolynomial.algebraMap_eq]
    rfl
  · intro k
    fin_cases k
    · simp[parameter]
    · simpa[parameter,show keep (2:Fin 3)=(2:Fin 4) from rfl] using
       congrArg Polynomial.C (mlr I 2)
 apply MvPolynomial.ringHom_ext
 · intro s
   simpa[ab6] using (RingHom.congr_fun hp s).symm
 · intro k
   simpa[ab6] using (congrArg Polynomial.C (mlr I k)).symm
private theorem mlh(I:Ideal dJB)(f:Integral 3)
  (hf:incl Seeds f∈mlf I 2):f∈mlf (dLj I) 2:=by
 rw[mlm] at hf ⊢
 have h:=RingHom.congr_fun (mlb I) f
 exact(Polynomial.map_eq_zero_iff (mls I)).mp (h.symm.trans hf)
private theorem mlj(f:Integral 3):
  incl SeedField (localize 3 f)=localize 4 (incl Seeds f):=
 (MvPolynomial.map_rename (algebraMap Seeds SeedField) keep f).symm
private theorem apI(I:Ideal dJB):
  dLq (dLj I) 2≤(dLq I 2).comap (incl SeedField).toRingHom:=by
 refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
 · intro p hp
   change incl SeedField (dIg 3 p)∈dLq I 2
   rw[←MvPolynomial.map_rename]
   exact(show I.map (dIg 4)≤dLq I 2 from le_sup_left)
    (Ideal.mem_map_of_mem (dIg 4) hp)
 · rintro q (rfl:q=dJA (2:Fin 3))
   change incl SeedField (dJA (2:Fin 3))∈dLq I 2
   have hy:incl SeedField (dJA (2:Fin 3))=dJA (2:Fin 4):=by
    simp[dJA,show keep (2:Fin 3)=(2:Fin 4) from rfl]
   rw[hy]
   exact(show Ideal.span {dJA (2:Fin 4)}≤dLq I 2 from le_sup_right)
    (Ideal.mem_span_singleton_self _)
private theorem mlk(I:Ideal dJB)(f:Integral 3)
  (hf:localize 4 (incl Seeds f)∈dLq I 2):
  localize 3 f∈dLq (dLj I) 2:=by
 rw[←mll] at hf ⊢
 obtain⟨_,⟨d,hd,rfl⟩,hmem⟩:=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff (lR8 4)
   (Over 4) (mlf I 2) (incl Seeds f)).mp hf
 rw[IsLocalization.algebraMap_mem_map_algebraMap_iff (lR8 3)]
 refine⟨MvPolynomial.C d,Submonoid.mem_map_of_mem _ hd, ?_⟩
 apply mlh I
 simpa only[map_mul,MvPolynomial.rename_C] using hmem
private theorem mlx(I:Ideal dJB)(f:Over 3)
  (hf:incl SeedField f∈dLq I 2):
  f∈dLq (dLj I) 2:=by
 obtain⟨⟨g,m⟩,hm⟩:=IsLocalization.surj
  (M:=lR8 3) f
 obtain⟨d,hd,hdm⟩:=m.property
 have heq:f*MvPolynomial.C (algebraMap Seeds SeedField d)=localize 3 g:=by
  simpa only[←hdm,MvPolynomial.algebraMap_def,MvPolynomial.map_C] using hm
 have hg:localize 4 (incl Seeds g)∈dLq I 2:=by
  rw[←mlj, ←heq,map_mul]
  exact Ideal.mul_mem_right _ _ hf
 have hu:IsUnit (MvPolynomial.C (σ:=Fin 3) (algebraMap Seeds SeedField d)):=
  (IsLocalization.map_units SeedField (⟨d,hd⟩:nonZeroDivisors Seeds)).map MvPolynomial.C
 apply(Ideal.mul_unit_mem_iff_mem _ hu).mp
 rw[heq]
 exact mlk I g hg
private def toJet(I:Ideal dJB):dHJ (dLj I) →ₐ[SeedField] dJN I:=
 Ideal.quotientMapₐ (dLq I 2) (incl SeedField) (apI I)
theorem proof:l8x.c2:=by
 intro I
 refine⟨toJet I,(injective_iff_map_eq_zero _).mpr ?_⟩
 intro x hx
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
 apply Ideal.Quotient.eq_zero_iff_mem.mpr
 apply mlx I
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 simpa only[toJet,Ideal.quotient_map_mkₐ,Ideal.Quotient.mkₐ_eq_mk] using hx
end
end
end mk5
end
end
section
set_option maxSynthPendingDepth 8
namespace mk3
noncomputable section
section
open a6C dHs Polynomial
abbrev mk6:=MvPolynomial (Fin 1) FX
abbrev Fixed:=Polynomial (Polynomial mk6)
private def mlz(i:Fin 2):Fin 2 ≃ Fin 2:=Equiv.swap i 0
private theorem mlA(i:Fin 2):mlz i i=0:=
 Equiv.swap_apply_left i 0
private def mgN(i:Fin 2):Seeds ≃ₐ[FX] Polynomial mk6:=
 (MvPolynomial.renameEquiv FX (mlz i)).trans (MvPolynomial.finSuccEquiv FX 1)
private theorem mlC(i:Fin 2)(f:Seeds):
  (mgN i f).natDegree=f.degreeOf i:=by
 change (MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (mlz i) f)).natDegree=_
 rw[MvPolynomial.natDegree_finSuccEquiv, ←mlA i]
 exact MvPolynomial.degreeOf_rename_of_injective (mlz i).injective i
private theorem miR(i:Fin 2)(a:FX):
  mgN i (MvPolynomial.C a)=Polynomial.C (MvPolynomial.C a):=by
 change MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (mlz i) (MvPolynomial.C a))=_
 rw[MvPolynomial.rename_C,MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C]
 rfl
private theorem miS(i j:Fin 2):
  mgN i (MvPolynomial.X j) =
   if j=i then Polynomial.X else Polynomial.C (MvPolynomial.X 0):=by
 change MvPolynomial.finSuccEquiv FX 1 (MvPolynomial.rename (mlz i) (MvPolynomial.X j))=_
 rw[MvPolynomial.rename_X]
 by_cases h:j=i
 · subst j
   rw[ite_eq_left rfl,mlA,MvPolynomial.finSuccEquiv_X_zero]
 · have hj:mlz i j≠0:=by
    intro hz
    exact h ((mlz i).injective (hz.trans (mlA i).symm))
   have h1:mlz i j=(0:Fin 1).succ:=by
    apply Fin.ext
    have hjv:(mlz i j).val≠0:=fun hz=>hj (Fin.ext hz)
    have hb:=(mlz i j).isLt
    change (mlz i j).val=1
    omega
   rw[ite_eq_right h,h1,MvPolynomial.finSuccEquiv_X_succ]
private theorem mlD(i:Fin 2)(f:Seeds):
  (lGj i f).map (mgN i).toRingHom =
   taylor (Polynomial.X:Polynomial mk6) ((mgN i f).map Polynomial.C):=by
 let lhs:=(mapRingHom (mgN i).toRingHom).comp (lGj i)
 let rhs:=(taylorAlgHom (Polynomial.X:Polynomial mk6)).toRingHom.comp
  ((mapRingHom (Polynomial.C:mk6 →+* Polynomial mk6)).comp
   (mgN i).toRingHom)
 suffices h:lhs=rhs from RingHom.congr_fun h f
 apply MvPolynomial.ringHom_ext
 · intro a
   change (lGj i (MvPolynomial.C a)).map (mgN i).toRingHom =
    taylor _ ((mgN i (MvPolynomial.C a)).map Polynomial.C)
   simp[lGj,miR]
 · intro j
   change (lGj i (MvPolynomial.X j)).map (mgN i).toRingHom =
    taylor _ ((mgN i (MvPolynomial.X j)).map Polynomial.C)
   by_cases h:j=i
   · simp[lGj,miS,h]
     try ring
   · simp[lGj,miS,h]
private theorem mlB(i:Fin 2)(r:ℕ)(f:Seeds):
  mgN i ((lGj i f).coeff r)=hasseDeriv r (mgN i f):=by
 calc
  _=((lGj i f).map (mgN i).toRingHom).coeff r:=(coeff_map _ _).symm
  _=_:=by rw[mlD,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]
private theorem mjg{A:Type*} [CommSemiring A]
  (F:Polynomial (Polynomial A))(i j:ℕ):
  ((Bivariate.swap F).coeff i).coeff j=(F.coeff j).coeff i:=by
 induction F using Polynomial.induction_on' with
 | add P Q hp hq=>simp[hp,hq]
 | monomial n P=>
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>simp only[map_add,Polynomial.coeff_add,hp,hq]
  | monomial m c=>
   rw[Bivariate.swap_monomial_monomial]
   by_cases hi:m=i<;>by_cases hj:n=j<;>simp[Polynomial.coeff_monomial,hi,hj]
def view(i:Fin 2):Jet ≃+* Polynomial Fixed:=
 let inner:=((Polynomial.mapEquiv (mgN i).toRingEquiv).trans
  (Bivariate.swap (R:=mk6)).toRingEquiv)
 (Polynomial.mapEquiv inner).trans (Bivariate.swap (R:=Polynomial mk6)).toRingEquiv
private theorem mlI(i:Fin 2)(F:Jet)(n j k:ℕ):
  (((view i F).coeff n).coeff j).coeff k=(mgN i ((F.coeff j).coeff k)).coeff n:=by
 let inner:=((Polynomial.mapEquiv (mgN i).toRingEquiv).trans
  (Bivariate.swap (R:=mk6)).toRingEquiv)
 change (((Bivariate.swap (F.map inner.toRingHom)).coeff n).coeff j).coeff k=_
 rw[mjg,coeff_map]
 change ((Bivariate.swap ((F.coeff j).map (mgN i).toRingHom)).coeff n).coeff k=_
 rw[mjg,coeff_map]
 rfl
private theorem mk8{A B:Type*} [Semiring A][Semiring B]
  (F:Polynomial A)(f:A→B)(h0:f 0=0)(n:ℕ):
  (F.sum fun k c=>monomial k (f c)).coeff n=f (F.coeff n):=by
 classical
 rw[coeff_sum,Polynomial.sum,Finset.sum_eq_single n]
 · simp
 · intro k _ hkn
   simp[coeff_monomial,Finsupp.single_apply,hkn]
 · intro hn
   rw[notMem_support_iff.mp hn,h0,monomial_zero_right,coeff_zero]
private theorem mly(i:Fin 2)(r:ℕ)(F:Jet)(j k:ℕ):
  ((lF7 i r F).coeff j).coeff k=(lGj i ((F.coeff j).coeff k)).coeff r:=by
 unfold lF7
 rw[mk8,mk8]
 · simp
 · simp
theorem mlK(i:Fin 2)(r:ℕ)(F:Jet):
  view i (lF7 i r F)=hasseDeriv r (view i F):=by
 refine Polynomial.ext fun n=>Polynomial.ext fun j=>Polynomial.ext fun k=> ?_
 rw[mlI,mly,mlB,hasseDeriv_coeff]
 simp only[hasseDeriv_coeff,coeff_natCast_mul,mlI]
theorem mlJ(i:Fin 2)(F:Jet)(U:ℕ)
  (hbound:∀j k,((F.coeff j).coeff k).totalDegree≤U):
  (view i F).natDegree≤U:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro n hn
 refine Polynomial.ext fun j=>Polynomial.ext fun k=> ?_
 rw[mlI]
 simp only[Polynomial.coeff_zero]
 apply coeff_eq_zero_of_natDegree_lt
 rw[mlC]
 exact((MvPolynomial.degreeOf_le_totalDegree _ _).trans (hbound j k)).trans_lt hn
theorem mld(F:Jet)(hf:lFd F):
  ∃i:Fin 2,0<(view i F).natDegree:=by
 obtain⟨j,k,h⟩:=hf
 obtain⟨d,hd,hp⟩:=Finset.lt_sup_iff.mp h
 obtain⟨i,hi⟩:∃i,0<d i:=by
  by_contra! hzero
  have hz:d=0:=Finsupp.ext fun i=>Nat.eq_zero_of_le_zero (hzero i)
  simp[hz] at hp
 have hseed:0<(mgN i ((F.coeff j).coeff k)).natDegree:=by
  rw[mlC]
  exact hi.trans_le (MvPolynomial.monomial_le_degreeOf i hd)
 refine⟨i,hseed.trans_le (le_natDegree_of_ne_zero ?_)⟩
 intro hz
 have hc:=mlI i F (mgN i ((F.coeff j).coeff k)).natDegree j k
 rw[hz,Polynomial.coeff_zero,Polynomial.coeff_zero] at hc
 have hn:mgN i ((F.coeff j).coeff k)≠0:=by
  intro hn
  simp[hn] at hseed
 exact(leadingCoeff_ne_zero.mpr hn) hc.symm
end
section
open K1 a6C Polynomial
theorem mla{A:Type*} [CommRing A]{g f:Polynomial A}
  (hg:Prime g)(hd:¬ g∣g.derivative)(e:ℕ)
  (hall:∀r<e,g∣hasseDeriv r f):g^e∣f:=by
 let I:Ideal (Polynomial A):=Ideal.span ({g}:Set (Polynomial A))
 let:I.IsPrime:=(Ideal.span_singleton_prime hg.ne_zero).mpr hg
 let q:=Ideal.Quotient.mk I
 have hq (s:Polynomial A):q s=0↔g∣s:=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
 let shift:Polynomial A →+* Polynomial (Polynomial A ⧸ I):=
  (taylorAlgHom (q Polynomial.X)).toRingHom.comp (mapRingHom (q.comp Polynomial.C))
 have hcoeff (s:Polynomial A) (r:ℕ):
   (shift s).coeff r=q (hasseDeriv r s):=by
  change (taylor (q Polynomial.X) (s.map (q.comp Polynomial.C))).coeff r=_
  rw[taylor_coeff,hasseDeriv_map,eval_map, ←Polynomial.hom_eval₂,eval₂_C_X]
 have hzero (s:Polynomial A):(shift s).coeff 0=q s:=by
  rw[hcoeff,hasseDeriv_zero']
 have hone:(shift g).coeff 1≠0:=by
  rw[hcoeff,hasseDeriv_one']
  exact mt (hq _).mp hd
 obtain⟨T,hT⟩:(Polynomial.X:Polynomial (Polynomial A ⧸ I))∣shift g:=by
  rw[Polynomial.X_dvd_iff,hzero]
  exact(hq g).mpr (dvd_refl g)
 have hT0:T.coeff 0≠0:=by
  rw[hT,Polynomial.coeff_X_mul T 0] at hone
  exact hone
 have dUD (a:ℕ) (s:Polynomial A):
   (shift (g^a*s)).coeff a=T.coeff 0^a*(shift s).coeff 0:=by
  rw[map_mul,map_pow,hT,mul_pow]
  have hprod:(Polynomial.X^a*T^a)*shift s =
    (T^a*shift s)*Polynomial.X^a:=by ac_rfl
  rw[hprod]
  calc
   _=(T^a*shift s).coeff 0:=by
    simpa only[Nat.zero_add] using Polynomial.coeff_mul_X_pow (T^a*shift s) a 0
   _=_:=by
    change constantCoeff (T^a*shift s)=constantCoeff T^a*constantCoeff (shift s)
    rw[map_mul,map_pow]
 induction e with
 | zero=>simp
 | succ a ih=>
  obtain⟨s,hs⟩:=ih (fun r hr=>hall r (Nat.lt_succ_of_lt hr))
  have hz:=(hq _).mpr (hall a (Nat.lt_succ_self a))
  rw[hs, ←hcoeff,dUD,hzero] at hz
  have hdiv:=(hq s).mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hT0))
  obtain⟨t,ht⟩:=hdiv
  exact⟨t,by rw[hs,ht,pow_succ,mul_assoc]⟩
theorem mk9{A:Type*} [CommRing A][IsDomain A]{q:ℕ} [CharP A q]
  (g:Polynomial A)(hpos:0<g.natDegree)(hsmall:g.natDegree<q):
  ¬ g∣g.derivative:=by
 have hc:(g.natDegree:A)≠0:=by
  intro hz
  exact(not_le_of_gt hsmall) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff A q _).mp hz))
 have hlead:g.leadingCoeff≠0:=by
  apply leadingCoeff_ne_zero.mpr
  intro hz
  simp[hz] at hpos
 have hcoeff:g.derivative.coeff (g.natDegree-1)≠0:=by
  rw[coeff_derivative, ←Nat.cast_add_one,Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]
  exact mul_ne_zero hlead hc
 have hn:g.derivative≠0:=by
  intro hz
  exact hcoeff (by simp[hz])
 intro hdiv
 exact(not_le_of_gt (natDegree_derivative_lt hpos.ne')) (natDegree_le_of_dvd hdiv hn)
theorem proof:lEP.c1:=by
 intro G P R U e hG _ hmove hP hGP hsmall hcaps hhasse
 obtain⟨i,hpos⟩:=mld G hmove
 have hbound:(view i G).natDegree<p:=
  ((natDegree_le_of_dvd ((map_dvd_iff (view i)).mpr hGP)
   ((view i).map_ne_zero_iff.mpr hP)).trans (mlJ i P U hcaps)).trans_lt hsmall
 let:CharP FX p:=charP_of_injective_ringHom dLt.injective p
 let:CharP mk6 p:=charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) FX) p
 have hirr:Irreducible (view i G):=(MulEquiv.irreducible_iff (view i)).mpr hG
 have hprime:Prime (view i G):=UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
 apply(map_dvd_iff (view i)).mp
 rw[map_pow]
 apply mla hprime (mk9 _ hpos hbound)
 intro r hr
 rw[←mlK]
 exact(map_dvd_iff (view i)).mpr (hhasse i r hr)
end
end
end mk3
end
end
section
namespace mfr
open lER Polynomial
theorem mle(F:lEG)(y v:lE9)(k:ℕ)
  (h:∀a b:ℕ,a+b<k →
   (hasseDeriv a ((hasseDeriv b F).eval (C v))).eval y=0):
  F∈lFr y v^k:=by
 let I:=lFr y v
 let yDiff:=Polynomial.X (R:=lE9)-C y
 let vDiff:=Polynomial.X (R:=Polynomial lE9)-C (C v)
 have hY:C yDiff∈I:=Ideal.subset_span (by simp[yDiff])
 have hV:vDiff∈I:=Ideal.subset_span (by simp[vDiff])
 suffices hsum:(taylor (C v) F).sum (fun b B=>C B*vDiff^b)∈I^k by
  simpa only[vDiff,sum_taylor_eq] using hsum
 unfold Polynomial.sum
 apply Ideal.sum_mem
 intro b _
 let B:=(taylor (C v) F).coeff b
 change C B*vDiff^b∈I^k
 have hB:(taylor y B).sum (fun a c=>C c*yDiff^a)=B:=
  sum_taylor_eq B y
 rw[←hB]
 unfold Polynomial.sum
 rw[map_sum,Finset.sum_mul]
 apply Ideal.sum_mem
 intro a _
 rw[map_mul,map_pow,mul_assoc]
 by_cases hab:a+b<k
 · have hc:(taylor y B).coeff a=0:=by
    simpa only[B,taylor_coeff] using h a b hab
   simp[hc]
 · apply Ideal.mul_mem_left
   apply Ideal.pow_le_pow_right (le_of_not_gt hab)
   rw[Ideal.IsTwoSided.pow_add]
   exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hY a) (Ideal.pow_mem_pow hV b)
end mfr
end
end
