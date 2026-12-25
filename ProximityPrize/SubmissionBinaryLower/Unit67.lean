import ProximityPrize.SubmissionBinaryLower.Compose67
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem constant67 [IsAlgClosed F] {e c M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree≤21)
 (eq:c^64=e*M) (cap:∀x:F,M.rootMultiplicity x≤2):
 c.natDegree=0 ∧ e.natDegree=0:=by
 have cz:c.natDegree=0:=by
  by_contra nz
  have nd:c.degree≠0:=by intro d;apply nz;rw[natDegree,d];rfl
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root c nd
  have dv:(Polynomial.X-C x)^64∣e*M:=eq ▸ pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx) 64
  have m:=(le_rootMultiplicity_iff (mul_ne_zero en mn)).mpr dv
  rw[rootMultiplicity_mul (mul_ne_zero en mn)] at m
  have h:=cap x
  have t:e.rootMultiplicity x≤e.natDegree:=by
   classical
   rw[←count_roots]
   exact (Multiset.count_le_card _ _).trans (card_roots' _)
  omega
 have h:=congrArg natDegree eq
 rw[natDegree_pow,natDegree_mul en mn,cz] at h
 exact ⟨cz,by omega⟩

private theorem quo67 {c:F[X]} (cn:c≠0) (cz:c.natDegree=0) (u:F[X]):
 ∃v:F[X],u=c*v ∧ u.natDegree=v.natDegree:=by
 obtain ⟨x,hx⟩:=natDegree_eq_zero.mp cz
 have nx:x≠0:=by intro z;apply cn;rw[←hx,z,map_zero]
 exact ⟨C x⁻¹*u,by rw[←hx,←mul_assoc,←map_mul,mul_inv_cancel₀ nx,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero nx)).symm⟩

theorem unit67 [IsAlgClosed F] (η:BF64 →+* F) {c d f g p e M:F[X]}
 (mn:M≠0) (cn:c≠0) (en:e≠0) (de:e.natDegree≤21)
 (hp:246≤p.natDegree) (dp:p.natDegree≤269)
 (dd:d.natDegree≤6) (df:f.natDegree≤6) (dg:g.natDegree≤6)
 (eq:c^64=e*M) (cap:∀x:F,M.rootMultiplicity x≤2)
 (low:c*e^2*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*c^64=e*(linear η rowY*c^64+(d^64*(linear η lowIndex4)^2+f^64*linear η lowIndex4+g^64))):False:=by
 obtain ⟨cz,ez⟩:=constant67 mn cn en de eq cap
 obtain ⟨t,tp,td⟩:=quo67 en ez p
 obtain ⟨D,du,Dd⟩:=quo67 cn cz d
 obtain ⟨B,bu,Bd⟩:=quo67 cn cz f
 obtain ⟨G,gu,Gd⟩:=quo67 cn cz g
 apply compose67 (d:=D) (f:=B) (g:=G) (t:=t) η (by omega) (by omega)
    (by omega) (by omega) (by omega)
 ·apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  rw[du,bu,gu,tp] at low
  rw[←CharTwo.neg_eq (D*t^2+B*t+G)]
  linear_combination low
 apply mul_left_cancel₀ (mul_ne_zero en (pow_ne_zero 64 cn))
 rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at high
 linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
