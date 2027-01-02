import ProximityPrize.SubmissionLower.LinearFlexSumG19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 18000000
set_option maxRecDepth 50000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
noncomputable section
namespace aaa.adI.hI3
theorem m2L:m2K 0:=by decide+kernel
theorem m2M:m2K 1:=by decide+kernel
theorem m2N:m2K 2:=by decide+kernel
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
theorem m2O:m2K 3:=by decide+kernel
theorem m2P:m2K 4:=by decide+kernel
theorem m2Q:m2K 5:=by decide+kernel
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
theorem m2R:m2K 6:=by decide+kernel
theorem m2S:m2K 7:=by decide+kernel
theorem m2T:m2K 8:=by decide+kernel
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
theorem m2W:m2K 9:=by decide+kernel
theorem m2U:m2K 10:=by decide+kernel
theorem m2V:m2K 11:=by decide+kernel
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
theorem m2X:m2K 12 :=Kq
theorem m2Y:m2K 13 :=Kq
theorem m2Z:m2K 14 :=Kq
theorem m20:m2K 15 :=Kq
theorem m21:m2K 16 :=Kq
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
theorem m22:m2K 17 :=Kq
theorem m23:m2K 18 :=Kq
theorem m24:m2K 19 :=Kq
theorem m25:m2K 20 :=Kq
theorem m26:m2K 21 :=Kq
theorem m27:m2K 22 :=Kq
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
theorem m28:m2K 23 :=Kq
theorem m29:m2K 24 :=Kq
theorem m3a:m2K 25 :=Kq
theorem m3b:m2K 26 :=Kq
theorem m3c:m2K 27 :=Kq
theorem m3d:m2K 28 :=Kq
theorem m3e:m2K 29 :=Kq
theorem m3f:m2K 30 :=Kq
theorem m3g:m2K 31 :=Kq
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
theorem m4O(d:ℕ)(hd:d<32):m2K d:=by
 interval_cases d
 · exact m2L
 · exact m2M
 · exact m2N
 · exact m2O
 · exact m2P
 · exact m2Q
 · exact m2R
 · exact m2S
 · exact m2T
 · exact m2W
 · exact m2U
 · exact m2V
 · exact m2X
 · exact m2Y
 · exact m2Z
 · exact m20
 · exact m21
 · exact m22
 · exact m23
 · exact m24
 · exact m25
 · exact m26
 · exact m27
 · exact m28
 · exact m29
 · exact m3a
 · exact m3b
 · exact m3c
 · exact m3d
 · exact m3e
 · exact m3f
 · exact m3g
theorem m4N:m2i base 132167 (158*178276)=50348673646019∧base.aav 0≤192618437:=by
 refine⟨?_,(m2p base m4Q (fun d hd=>(m4O d hd).2)).trans (by decide+kernel)⟩
 rw[m2m base _ m4P (fun d hd=>(m4O d hd).1)]
 decide+kernel
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
theorem bhu:262144*aDc<capacity 178276 132167:=m2q m4N m4S
end aaa.adI.hI3
end
end
section
noncomputable section
namespace aaa.adI.hI3
open ProximityPrize.Benchmark abk.Protocol
variable{k:Type} [Field k][CharP k 2130706433]
/-- A simultaneous ninth-order relation with the four primary variables. -/
theorem hK9(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167):
  ∃(F:ahI k) (G:Fin 6→ahI k),Result ρ fam F G:=
 m3U ρ fam fit bhu
/-- The same relation over the rational function field, with natural number
    indices and all entries after the sixth extended by zero. -/
theorem m3T(ρ:K →+* k)(fam:Family)(fit:ajh fam 132167)
  (E:Type)[Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP E 2130706433]:
  ∃(P:MvPolynomial (Fin 4) E) (Q:ℕ→MvPolynomial (Fin 4) E),
   hIZ k E (ajD E ρ fam) fam.aaR P Q:=by
 obtain⟨F,G,h⟩:=hK9 ρ fam fit
 exact⟨_,_,h.toField⟩
end aaa.adI.hI3
end
end
end
