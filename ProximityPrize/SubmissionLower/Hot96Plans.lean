import ProximityPrize.SubmissionLower.Proof08Ticket95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
namespace Koala6979.Proof08
noncomputable section

def flat96 (b j t l:ℕ) : Plan:=⟨b,j,t,b+5*j,0,⟨0,0,0⟩,0,0,0,0,l⟩
def free96_29 : Plan := flat96 29 13 1 52700000000000000

private theorem ufree96_291:Covers free96_29 1 3 15 5:=
  checked 14 5174004219903469 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_292:Covers free96_29 1 6 15 8:=
  checked 14 12289953790031236 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_293:Covers free96_29 1 3 15 8:=
  byIndex 5 ufree96_291 ufree96_292
private theorem ufree96_294:Covers free96_29 16 3 29 5:=
  checked 14 10118683768339789 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_295:Covers free96_29 16 6 22 8:=
  checked 14 18361635257714116 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_296:Covers free96_29 23 6 29 7:=
  checked 14 17469507613599774 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_297:Covers free96_29 23 8 29 8:=
  checked 14 24433316725396996 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_298:Covers free96_29 23 6 29 8:=
  byIndex 7 ufree96_296 ufree96_297
private theorem ufree96_299:Covers free96_29 16 6 29 8:=
  byTotal 22 ufree96_295 ufree96_298
private theorem ufree96_2910:Covers free96_29 16 3 29 8:=
  byIndex 5 ufree96_294 ufree96_299
private theorem ufree96_2911:Covers free96_29 1 3 29 8:=
  byTotal 15 ufree96_293 ufree96_2910
private theorem ufree96_2912:Covers free96_29 1 9 4 10:=
  checked 15 9687916304542420 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2913:Covers free96_29 1 11 4 11:=
  empty_tile (by decide)
private theorem ufree96_2914:Covers free96_29 1 9 4 11:=
  byIndex 10 ufree96_2912 ufree96_2913
private theorem ufree96_2915:Covers free96_29 5 9 8 10:=
  checked 15 11188782623169460 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2916:Covers free96_29 5 11 8 11:=
  checked 14 15923410524065585 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2917:Covers free96_29 5 9 8 11:=
  byIndex 10 ufree96_2915 ufree96_2916
private theorem ufree96_2918:Covers free96_29 1 9 8 11:=
  byTotal 4 ufree96_2914 ufree96_2917
private theorem ufree96_2919:Covers free96_29 1 12 8 13:=
  checked 15 22968958410539860 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2920:Covers free96_29 1 9 8 13:=
  byIndex 11 ufree96_2918 ufree96_2919
private theorem ufree96_2921:Covers free96_29 9 9 15 10:=
  checked 15 18576604816427580 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2922:Covers free96_29 9 11 15 11:=
  checked 14 24687281873458538 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2923:Covers free96_29 9 9 15 11:=
  byIndex 10 ufree96_2921 ufree96_2922
private theorem ufree96_2924:Covers free96_29 9 12 15 13:=
  checked 15 31243357448151000 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2925:Covers free96_29 9 9 15 13:=
  byIndex 11 ufree96_2923 ufree96_2924
private theorem ufree96_2926:Covers free96_29 1 9 15 13:=
  byTotal 8 ufree96_2920 ufree96_2925
private theorem ufree96_2927:Covers free96_29 16 9 22 10:=
  checked 15 28194638604187180 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2928:Covers free96_29 16 11 22 11:=
  checked 14 37832113057217803 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2929:Covers free96_29 16 9 22 11:=
  byIndex 10 ufree96_2927 ufree96_2928
private theorem ufree96_2930:Covers free96_29 16 12 19 13:=
  checked 15 41370604304612680 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2931:Covers free96_29 20 12 22 12:=
  checked 15 41622534007635220 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2932:Covers free96_29 20 13 22 13:=
  checked 26 25547498841891620 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2933:Covers free96_29 20 12 22 13:=
  byIndex 12 ufree96_2931 ufree96_2932
private theorem ufree96_2934:Covers free96_29 16 12 22 13:=
  byTotal 19 ufree96_2930 ufree96_2933
private theorem ufree96_2935:Covers free96_29 16 9 22 13:=
  byIndex 11 ufree96_2929 ufree96_2934
private theorem ufree96_2936:Covers free96_29 23 9 26 10:=
  checked 15 33690657911478380 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2937:Covers free96_29 27 9 29 9:=
  checked 15 29682822782369000 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2938:Covers free96_29 27 10 29 10:=
  checked 15 37812672391946780 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2939:Covers free96_29 27 9 29 10:=
  byIndex 9 ufree96_2937 ufree96_2938
private theorem ufree96_2940:Covers free96_29 23 9 29 10:=
  byTotal 26 ufree96_2936 ufree96_2939
private theorem ufree96_2941:Covers free96_29 23 11 24 11:=
  checked 14 41587779109720450 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2942:Covers free96_29 25 11 25 11:=
  checked 14 43465612135971774 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2943:Covers free96_29 26 11 26 11:=
  checked 15 41564824732037840 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2944:Covers free96_29 25 11 26 11:=
  byTotal 25 ufree96_2942 ufree96_2943
private theorem ufree96_2945:Covers free96_29 23 11 26 11:=
  byTotal 24 ufree96_2941 ufree96_2944
private theorem ufree96_2946:Covers free96_29 27 11 29 11:=
  checked 18 37383092443383184 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2947:Covers free96_29 23 11 29 11:=
  byTotal 26 ufree96_2945 ufree96_2946
private theorem ufree96_2948:Covers free96_29 23 9 29 11:=
  byIndex 10 ufree96_2940 ufree96_2947
private theorem ufree96_2949:Covers free96_29 23 12 29 13:=
  checked 21 44459147630511253 rfl (by decide) (by unfold Allows; decide)
private theorem ufree96_2950:Covers free96_29 23 9 29 13:=
  byIndex 11 ufree96_2948 ufree96_2949
private theorem ufree96_2951:Covers free96_29 16 9 29 13:=
  byTotal 22 ufree96_2935 ufree96_2950
private theorem ufree96_2952:Covers free96_29 1 9 29 13:=
  byTotal 15 ufree96_2926 ufree96_2951
private theorem ufree96_2953:Covers free96_29 1 3 29 13:=
  byIndex 8 ufree96_2911 ufree96_2952
private theorem lfree96_291:LowCovers free96_29 1 2 29 13:=
  checkedLow 382436082696024 rfl (by unfold Allows; decide)
theorem free96_29_cert:Certified free96_29 ∧ LowCertified free96_29:=
  ⟨ufree96_2953,lfree96_291⟩


end
end Koala6979.Proof08
