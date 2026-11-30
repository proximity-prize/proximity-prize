import Mathlib.Tactic
set_option Elab.async false

set_option maxHeartbeats 30000000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NonzeroP0

private theorem max_choice (a b : ℚ) : max a b = a ∨ max a b = b := by
  rcases le_total a b with h | h
  · exact Or.inr (max_eq_right h)
  · exact Or.inl (max_eq_left h)


theorem core_total_P0 («t» «a» «h» «ph» «eps» «k» «r» «E» «xi» «d1» «dy» «fo» «dz» «d2» «mm» «B» «n0» «n1» «n3» «exceptional» «wf» «z9» «z10» : ℚ)
    (h0 : («n0» ≥ (0 : ℚ)))
    (h1 : («n0» ≤ (3499 : ℚ)))
    (h2 : («exceptional» ≥ (0 : ℚ)))
    (h3 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h4 : («wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * «n3»))))
    (h5 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h6 : («eps» = (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))))
    (h7 : ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ (max «k» «E»)))
    (h8 : («wf» = («t» + (5242874 : ℚ))))
    (h9 : («n1» ≤ («t» + (6999 : ℚ))))
    (h10 : («n3» > (0 : ℚ)))
    (h11 : ((((2 : ℚ) * «fo») + (1 : ℚ)) ≤ «d1»))
    (h12 : ((((3 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) + ((18 : ℚ) * (max ((524288 : ℚ) - «B» - «dz») (((524288 : ℚ) + «d1» + «dy») - («E» / (2 : ℚ)))))) ≤ (((18 : ℚ) * «k») + ((4 : ℚ) * «a») + ((6 : ℚ) * «d2») + (((60 : ℚ) * «n0») + ((56 : ℚ) * «n1») + ((-3 : ℚ) * «exceptional») + ((-79 : ℚ) * «n3»)))))
    (h13 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h14 : ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)))
    (h15 : (((«a» + «r» + «fo») - «d1» - «dy») ≤ (max ((«t» / (2 : ℚ)) - (1 : ℚ)) ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
    (h16 : («E» ≤ (max (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) (((2 : ℚ) * «r») + «ph» + (max ((«a» + «h») / (2 : ℚ)) («ph» + (1 : ℚ)))))))
    (h17 : («E» ≤ (max «k» (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))))
    (h18 : («a» ≤ «t»))
    (h19 : («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))))
    (h20 : ((«a» + «h») = (((2 : ℚ) * «d1») + ((4 : ℚ) * «dy») + «mm»)))
    (h21 : («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))))
    (h22 : («d1» = (((2 : ℚ) * «d2») + ((4 : ℚ) * «dy») + «mm»)))
    (h23 : («fo» = («d2» + ((2 : ℚ) * «dy»))))
    (h24 : («ph» = («d1» + ((2 : ℚ) * «dy»))))
    (h25 : («xi» = (max (0 : ℚ) (max ((«a» + ((4 : ℚ) * «eps»)) - «t») ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»)))))
    : False := by
  let aux0 : ℚ := (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))
  have aux0a : ((0 : ℚ) ≤ aux0) := le_max_left _ _
  let aux1 : ℚ := (max «k» «E»)
  have aux1a : («k» ≤ aux1) := le_max_left _ _
  have aux1b : («E» ≤ aux1) := le_max_right _ _
  have aux1c : aux1 = «k» ∨ aux1 = «E» := max_choice _ _
  let aux2 : ℚ := (max ((524288 : ℚ) - «B» - «dz») (((524288 : ℚ) + «d1» + «dy») - («E» / (2 : ℚ))))
  have aux2b : ((((524288 : ℚ) + «d1» + «dy») - («E» / (2 : ℚ))) ≤ aux2) := le_max_right _ _
  let aux3 : ℚ := (max ((«t» / (2 : ℚ)) - (1 : ℚ)) ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
  have aux3a : (((«t» / (2 : ℚ)) - (1 : ℚ)) ≤ aux3) := le_max_left _ _
  have aux3b : (((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) ≤ aux3) := le_max_right _ _
  have aux3c : aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)) ∨ aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) := max_choice _ _
  let aux4 : ℚ := (max ((«a» + «h») / (2 : ℚ)) («ph» + (1 : ℚ)))
  have aux4a : (((«a» + «h») / (2 : ℚ)) ≤ aux4) := le_max_left _ _
  have aux4b : ((«ph» + (1 : ℚ)) ≤ aux4) := le_max_right _ _
  have aux4c : aux4 = ((«a» + «h») / (2 : ℚ)) ∨ aux4 = («ph» + (1 : ℚ)) := max_choice _ _
  let aux5 : ℚ := (max (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) (((2 : ℚ) * «r») + «ph» + aux4))
  have aux5b : ((((2 : ℚ) * «r») + «ph» + aux4) ≤ aux5) := le_max_right _ _
  have aux5c : aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) ∨ aux5 = (((2 : ℚ) * «r») + «ph» + aux4) := max_choice _ _
  let aux6 : ℚ := (max «k» (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))
  have aux6a : («k» ≤ aux6) := le_max_left _ _
  have aux6b : ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ aux6) := le_max_right _ _
  have aux6c : aux6 = «k» ∨ aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) := max_choice _ _
  let aux7 : ℚ := (max ((«a» + ((4 : ℚ) * «eps»)) - «t») ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))
  have aux7a : (((«a» + ((4 : ℚ) * «eps»)) - «t») ≤ aux7) := le_max_left _ _
  have aux7b : (((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t») ≤ aux7) := le_max_right _ _
  have aux7c : aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t») ∨ aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t») := max_choice _ _
  let aux8 : ℚ := (max (0 : ℚ) aux7)
  have aux8a : ((0 : ℚ) ≤ aux8) := le_max_left _ _
  have aux8b : (aux7 ≤ aux8) := le_max_right _ _
  have aux8c : aux8 = (0 : ℚ) ∨ aux8 = aux7 := max_choice _ _
  change («n0» ≥ (0 : ℚ)) at h0
  have l0r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≤ (3499 : ℚ)) at h1
  have l1r0 : («n0» ≤ (3499 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («exceptional» ≥ (0 : ℚ)) at h2
  have l2r0 : («exceptional» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h3
  have l3r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change («wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * «n3»))) at h4
  have l4r0 : («wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * «n3»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h5
  have l5 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change («eps» = aux0) at h6
  have l6r0 : («eps» = aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ aux1) at h7
  have l7r0 : ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ aux1) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change («wf» = («t» + (5242874 : ℚ))) at h8
  have l8r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change («n1» ≤ («t» + (6999 : ℚ))) at h9
  have l9r0 : («n1» ≤ («t» + (6999 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change («n3» > (0 : ℚ)) at h10
  have l10r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change ((((2 : ℚ) * «fo») + (1 : ℚ)) ≤ «d1») at h11
  have l11r0 : ((((2 : ℚ) * «fo») + (1 : ℚ)) ≤ «d1») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change ((((3 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) + ((18 : ℚ) * aux2)) ≤ (((18 : ℚ) * «k») + ((4 : ℚ) * «a») + ((6 : ℚ) * «d2») + (((60 : ℚ) * «n0») + ((56 : ℚ) * «n1») + ((-3 : ℚ) * «exceptional») + ((-79 : ℚ) * «n3»)))) at h12
  have l12r0 : ((((3 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) + ((18 : ℚ) * aux2)) ≤ (((18 : ℚ) * «k») + ((4 : ℚ) * «a») + ((6 : ℚ) * «d2») + (((60 : ℚ) * «n0») + ((56 : ℚ) * «n1») + ((-3 : ℚ) * «exceptional») + ((-79 : ℚ) * «n3»)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change ((«h» + (2 : ℚ)) ≤ «t») at h13
  have l13r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)) at h14
  have l14r0 : ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change (((«a» + «r» + «fo») - «d1» - «dy») ≤ aux3) at h15
  have l15r0 : (((«a» + «r» + «fo») - «d1» - «dy») ≤ aux3) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change («E» ≤ aux5) at h16
  have l16r0 : («E» ≤ aux5) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change («E» ≤ aux6) at h17
  have l17r0 : («E» ≤ aux6) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change («a» ≤ «t») at h18
  have l18r0 : («a» ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))) at h19
  have l19r0 : («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change ((«a» + «h») = (((2 : ℚ) * «d1») + ((4 : ℚ) * «dy») + «mm»)) at h20
  have l20r0 : ((«a» + «h») = (((2 : ℚ) * «d1») + ((4 : ℚ) * «dy») + «mm»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))) at h21
  have l21r0 : («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change («d1» = (((2 : ℚ) * «d2») + ((4 : ℚ) * «dy») + «mm»)) at h22
  have l22r0 : («d1» = (((2 : ℚ) * «d2») + ((4 : ℚ) * «dy») + «mm»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change («fo» = («d2» + ((2 : ℚ) * «dy»))) at h23
  have l23r0 : («fo» = («d2» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  change («ph» = («d1» + ((2 : ℚ) * «dy»))) at h24
  have l24r0 : («ph» = («d1» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h24
  change («xi» = aux8) at h25
  have l25r0 : («xi» = aux8) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h25
  have close0 (l5c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l10r0, l1r0, l3r0, l4r0, l5c0r0, l8r0, l9r0]
  have close1 (l5c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l10r0, l1r0, l3r0, l4r0, l5c1r0, l8r0, l9r0]
  have close2 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close3 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close4 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close5 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close6 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close7 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close8 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close9 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close10 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close11 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close12 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close13 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close14 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close15 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close16 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close17 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close18 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close19 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close20 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close21 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close22 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c2r0, l8r0]
  have close23 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c3r0, l8r0]
  have close24 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c4r0, l8r0]
  have close25 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c5r0, l8r0]
  have close26 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close27 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close28 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close29 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close30 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close31 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close32 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close33 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close34 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux6a, aux6c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close35 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux6a, aux6c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close36 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux6a, aux6c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close37 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux6a, aux6c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close38 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c2r0, l7r0, l8r0]
  have close39 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c3r0, l7r0, l8r0]
  have close40 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c4r0, l7r0, l8r0]
  have close41 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c1, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c5r0, l7r0, l8r0]
  have close42 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux6a, aux6c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close43 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux6a, aux6c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close44 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux6a, aux6c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close45 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux6a, aux6c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close46 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l8r0]
  have close47 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l8r0]
  have close48 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l8r0]
  have close49 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l8r0]
  have close50 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux5c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close51 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux5c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close52 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux5c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close53 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux5c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close54 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux5c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close55 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux5c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close56 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux5c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close57 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux5c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close58 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close59 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close60 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close61 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close62 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux7c1, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close63 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux7c1, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close64 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux7c1, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close65 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux7c1, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close66 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close67 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close68 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close69 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close70 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux6b, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c2r0, l8r0]
  have close71 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux6b, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c3r0, l8r0]
  have close72 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux6b, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c4r0, l8r0]
  have close73 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux6b, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c5r0, l8r0]
  have close74 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close75 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close76 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close77 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close78 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close79 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close80 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close81 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close82 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close83 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close84 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close85 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close86 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c2r0, l7r0, l8r0]
  have close87 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c3r0, l7r0, l8r0]
  have close88 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c4r0, l7r0, l8r0]
  have close89 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c5r0, l7r0, l8r0]
  have close90 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close91 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close92 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close93 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close94 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4a, aux4c1, aux6a, aux6c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close95 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4a, aux4c1, aux6a, aux6c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close96 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4a, aux4c1, aux6a, aux6c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close97 (aux1c0 : (aux1 = «k»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3b, aux3c0, aux4a, aux4c1, aux6a, aux6c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l14r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close98 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close99 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close100 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close101 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close102 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l18r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close103 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l18r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close104 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l18r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close105 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l18r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close106 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4b, aux4c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close107 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close108 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close109 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close110 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close111 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close112 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close113 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close114 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close115 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close116 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close117 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close118 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close119 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close120 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close121 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c0, aux5c1, aux6b, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close122 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux4c0, aux5c1, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close123 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux4c0, aux5c1, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close124 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux4c0, aux5c1, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close125 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux4c0, aux5c1, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close126 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l8r0]
  have close127 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l8r0]
  have close128 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l8r0]
  have close129 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l8r0]
  have close130 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l8r0]
  have close131 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l8r0]
  have close132 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l8r0]
  have close133 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux7c0, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l8r0]
  have close134 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l8r0]
  have close135 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l8r0]
  have close136 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l8r0]
  have close137 (aux1c0 : (aux1 = «k»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l8r0]
  have close138 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux4c0, aux5c1, aux6a, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close139 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close140 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close141 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close142 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close143 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3a, aux3c1, aux5c0, aux7c0, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close144 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3a, aux3c1, aux5c0, aux7c0, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close145 (aux1c0 : (aux1 = «k»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux5c0, aux7c0, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close146 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3a, aux3c1, aux5c0, aux7c0, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close147 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux5c0, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close148 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux5c0, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close149 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux5c0, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close150 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux5c0, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close151 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close152 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close153 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close154 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l14r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close155 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close156 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close157 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close158 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close159 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux6b, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close160 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux6b, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close161 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux6b, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close162 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux6b, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close163 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close164 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close165 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close166 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close167 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close168 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close169 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close170 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4c1, aux5c1, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close171 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux4c1, aux5c1, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l8r0]
  have close172 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l8r0]
  have close173 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l8r0]
  have close174 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l8r0]
  have close175 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l23r0, l24r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l8r0]
  have close176 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux6a, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close177 (aux1c0 : (aux1 = «k»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close178 (aux1c0 : (aux1 = «k»)) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux4c1, aux5c1, aux6a, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close179 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close180 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close181 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close182 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close183 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close184 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close185 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close186 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close187 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close188 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close189 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close190 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close191 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close192 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close193 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close194 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close195 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5b, aux5c0, aux6c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close196 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5b, aux5c0, aux6c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close197 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5b, aux5c0, aux6c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close198 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5b, aux5c0, aux6c1, aux7b, aux7c0, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close199 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c1, aux7c0, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close200 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c1, aux7c0, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close201 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c1, aux7c0, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close202 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c1, aux7c0, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close203 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5b, aux5c0, aux6c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close204 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5b, aux5c0, aux6c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close205 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5b, aux5c0, aux6c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close206 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux4c0, aux5b, aux5c0, aux6c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close207 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close208 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close209 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close210 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close211 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7b, aux7c0, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c2r0, l7r0, l8r0]
  have close212 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7b, aux7c0, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c3r0, l7r0, l8r0]
  have close213 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7b, aux7c0, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c4r0, l7r0, l8r0]
  have close214 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7b, aux7c0, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c5r0, l7r0, l8r0]
  have close215 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l8r0]
  have close216 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l8r0]
  have close217 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l8r0]
  have close218 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l8r0]
  have close219 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l7r0, l8r0]
  have close220 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l7r0, l8r0]
  have close221 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l7r0, l8r0]
  have close222 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l7r0, l8r0]
  have close223 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close224 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close225 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close226 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c0, aux7b, aux7c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close227 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close228 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close229 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close230 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux5c0, aux6c0, aux7c0, aux8a, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close231 (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux5c0, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close232 (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux5c0, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close233 (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux5c0, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close234 (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux5c0, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close235 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close236 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close237 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close238 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux5c0, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close239 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close240 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close241 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close242 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close243 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close244 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close245 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close246 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close247 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close248 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close249 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close250 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3b, aux3c0, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l14r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close251 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux6b, aux6c0, aux7b, aux7c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c2r0, l8r0]
  have close252 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux6b, aux6c0, aux7b, aux7c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c3r0, l8r0]
  have close253 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux6b, aux6c0, aux7b, aux7c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c4r0, l8r0]
  have close254 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux6b, aux6c0, aux7b, aux7c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c5r0, l8r0]
  have close255 (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c1, aux5c1, aux6b, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close256 (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c1, aux5c1, aux6b, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close257 (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c1, aux5c1, aux6b, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close258 (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c1, aux5c1, aux6b, aux6c0, aux7b, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close259 (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c1, aux5c1, aux6c0, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l17r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close260 (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c1, aux5c1, aux6c0, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l17r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close261 (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c1, aux5c1, aux6c0, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l17r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close262 (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4c1, aux5c1, aux6c0, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l17r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close263 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7b, aux7c0, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c2r0, l7r0, l8r0]
  have close264 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7b, aux7c0, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c3r0, l7r0, l8r0]
  have close265 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7b, aux7c0, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c4r0, l7r0, l8r0]
  have close266 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7b, aux7c0, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c5r0, l7r0, l8r0]
  have close267 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l17r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close268 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l17r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close269 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l17r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close270 (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3b, aux3c0, aux6a, aux6c1, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l17r0, l19r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close271 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close272 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close273 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close274 (aux1c1 : (aux1 = «E»)) (aux3c0 : (aux3 = ((«t» / (2 : ℚ)) - (1 : ℚ)))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3b, aux3c0, aux4c1, aux5c1, aux7c1, aux8c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close275 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close276 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close277 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close278 (aux1c1 : (aux1 = «E»)) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux4c0, aux5c0, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close279 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close280 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close281 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close282 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close283 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close284 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close285 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close286 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close287 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5b, aux5c0, aux6a, aux6c1, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close288 (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux4b, aux4c0, aux5b, aux5c0, aux6a, aux6c1, aux7a, aux7b, aux8b, aux8c0, l0r0, l10r0, l12r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close289 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux5c0, aux6c1, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close290 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux5c0, aux6c1, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close291 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux5c0, aux6c1, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close292 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux5c0, aux6c1, aux7c0, aux8c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close293 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l8r0]
  have close294 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l8r0]
  have close295 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l8r0]
  have close296 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c0 : (aux4 = ((«a» + «h») / (2 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4b, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l22r0, l24r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l8r0]
  have close297 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close298 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close299 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close300 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux8c0, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close301 (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close302 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close303 (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close304 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c0 : (aux7 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux7c0, aux8c1, l0r0, l10r0, l11r0, l12r0, l14r0, l16r0, l17r0, l18r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close305 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close306 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close307 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close308 (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c0 : (aux6 = «k»)) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux2b, aux3a, aux3c1, aux5c0, aux6c0, aux7a, aux7c1, aux8c0, l0r0, l10r0, l12r0, l14r0, l16r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close309 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux5c0, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close310 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close311 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux5c0, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close312 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux5c0, aux7a, aux7c1, aux8a, aux8c1, l0r0, l10r0, l12r0, l13r0, l16r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close313 (aux1c1 : (aux1 = «E»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close314 (aux1c1 : (aux1 = «E»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close315 (aux1c1 : (aux1 = «E»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close316 (aux1c1 : (aux1 = «E»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux8b, aux8c0, l0r0, l10r0, l11r0, l12r0, l16r0, l17r0, l21r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close317 (aux1c1 : (aux1 = «E»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close318 (aux1c1 : (aux1 = «E»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close319 (aux1c1 : (aux1 = «E»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close320 (aux1c1 : (aux1 = «E»)) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c0 : (aux8 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8b, aux8c0, l0r0, l10r0, l12r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  have close321 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l8r0]
  have close322 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l8r0]
  have close323 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l8r0]
  have close324 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux5c0 : (aux5 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux6c1 : (aux6 = (((2 : ℚ) * «a») + ((4 : ℚ) * «r»)))) (aux7c1 : (aux7 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux8c1 : (aux8 = aux7)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4a, aux4b, aux5b, aux5c0, aux6c1, aux7a, aux7c1, aux8c1, l0r0, l10r0, l12r0, l13r0, l17r0, l20r0, l21r0, l22r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l8r0]
  have close325 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c2r0, l6r0, l8r0]
  have close326 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c3r0, l6r0, l8r0]
  have close327 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c4r0, l6r0, l8r0]
  have close328 (aux1c1 : (aux1 = «E»)) (aux3c1 : (aux3 = ((((«a» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux4c1 : (aux4 = («ph» + (1 : ℚ)))) (aux5c1 : (aux5 = (((2 : ℚ) * «r») + «ph» + aux4))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2b, aux3a, aux3c1, aux4a, aux4c1, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l20r0, l22r0, l23r0, l24r0, l2r0, l4r0, l5c5r0, l6r0, l8r0]
  rcases aux1c with aux1c0 | aux1c1
  · rcases aux3c with aux3c0 | aux3c1
    · rcases aux4c with aux4c0 | aux4c1
      · rcases aux5c with aux5c0 | aux5c1
        · rcases aux7c with aux7c0 | aux7c1
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close2 aux3c0 aux4c0 aux5c0 aux7c0 aux8c0 l5c2r0
              · exact close3 aux3c0 aux4c0 aux5c0 aux7c0 aux8c0 l5c3r0
              · exact close4 aux3c0 aux4c0 aux5c0 aux7c0 aux8c0 l5c4r0
              · exact close5 aux3c0 aux4c0 aux5c0 aux7c0 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close6 aux1c0 aux3c0 aux4c0 aux5c0 aux7c0 aux8c1 l5c2r0
              · exact close7 aux1c0 aux3c0 aux4c0 aux5c0 aux7c0 aux8c1 l5c3r0
              · exact close8 aux1c0 aux3c0 aux4c0 aux5c0 aux7c0 aux8c1 l5c4r0
              · exact close9 aux1c0 aux3c0 aux4c0 aux5c0 aux7c0 aux8c1 l5c5r0
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close10 aux1c0 aux4c0 aux5c0 aux8c0 l5c2r0
              · exact close11 aux1c0 aux4c0 aux5c0 aux8c0 l5c3r0
              · exact close12 aux1c0 aux4c0 aux5c0 aux8c0 l5c4r0
              · exact close13 aux1c0 aux4c0 aux5c0 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close14 aux3c0 aux4c0 aux5c0 aux7c1 aux8c1 l5c2r0
              · exact close15 aux3c0 aux4c0 aux5c0 aux7c1 aux8c1 l5c3r0
              · exact close16 aux3c0 aux4c0 aux5c0 aux7c1 aux8c1 l5c4r0
              · exact close17 aux3c0 aux4c0 aux5c0 aux7c1 aux8c1 l5c5r0
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close18 aux3c0 aux4c0 aux5c1 aux7c0 aux8c0 l5c2r0
                · exact close19 aux3c0 aux4c0 aux5c1 aux7c0 aux8c0 l5c3r0
                · exact close20 aux3c0 aux4c0 aux5c1 aux7c0 aux8c0 l5c4r0
                · exact close21 aux3c0 aux4c0 aux5c1 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close22 aux3c0 aux4c0 aux5c1 aux6c0 aux7c0 aux8c1 l5c2r0
                · exact close23 aux3c0 aux4c0 aux5c1 aux6c0 aux7c0 aux8c1 l5c3r0
                · exact close24 aux3c0 aux4c0 aux5c1 aux6c0 aux7c0 aux8c1 l5c4r0
                · exact close25 aux3c0 aux4c0 aux5c1 aux6c0 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close26 aux1c0 aux3c0 aux4c0 aux5c1 aux8c0 l5c2r0
                · exact close27 aux1c0 aux3c0 aux4c0 aux5c1 aux8c0 l5c3r0
                · exact close28 aux1c0 aux3c0 aux4c0 aux5c1 aux8c0 l5c4r0
                · exact close29 aux1c0 aux3c0 aux4c0 aux5c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close30 aux4c0 aux5c1 aux6c0 aux7c1 aux8c1 l5c2r0
                · exact close31 aux4c0 aux5c1 aux6c0 aux7c1 aux8c1 l5c3r0
                · exact close32 aux4c0 aux5c1 aux6c0 aux7c1 aux8c1 l5c4r0
                · exact close33 aux4c0 aux5c1 aux6c0 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close34 aux3c0 aux4c0 aux5c1 aux6c1 aux7c0 aux8c0 l5c2r0
                · exact close35 aux3c0 aux4c0 aux5c1 aux6c1 aux7c0 aux8c0 l5c3r0
                · exact close36 aux3c0 aux4c0 aux5c1 aux6c1 aux7c0 aux8c0 l5c4r0
                · exact close37 aux3c0 aux4c0 aux5c1 aux6c1 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close38 aux1c0 aux3c0 aux4c0 aux5c1 aux7c0 aux8c1 l5c2r0
                · exact close39 aux1c0 aux3c0 aux4c0 aux5c1 aux7c0 aux8c1 l5c3r0
                · exact close40 aux1c0 aux3c0 aux4c0 aux5c1 aux7c0 aux8c1 l5c4r0
                · exact close41 aux1c0 aux3c0 aux4c0 aux5c1 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close42 aux1c0 aux3c0 aux4c0 aux6c1 aux8c0 l5c2r0
                · exact close43 aux1c0 aux3c0 aux4c0 aux6c1 aux8c0 l5c3r0
                · exact close44 aux1c0 aux3c0 aux4c0 aux6c1 aux8c0 l5c4r0
                · exact close45 aux1c0 aux3c0 aux4c0 aux6c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close46 aux1c0 aux4c0 aux5c1 aux7c1 aux8c1 l5c2r0
                · exact close47 aux1c0 aux4c0 aux5c1 aux7c1 aux8c1 l5c3r0
                · exact close48 aux1c0 aux4c0 aux5c1 aux7c1 aux8c1 l5c4r0
                · exact close49 aux1c0 aux4c0 aux5c1 aux7c1 aux8c1 l5c5r0
      · rcases aux5c with aux5c0 | aux5c1
        · rcases aux7c with aux7c0 | aux7c1
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close50 aux1c0 aux3c0 aux5c0 aux7c0 aux8c0 l5c2r0
              · exact close51 aux1c0 aux3c0 aux5c0 aux7c0 aux8c0 l5c3r0
              · exact close52 aux1c0 aux3c0 aux5c0 aux7c0 aux8c0 l5c4r0
              · exact close53 aux1c0 aux3c0 aux5c0 aux7c0 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close54 aux1c0 aux3c0 aux5c0 aux7c0 aux8c1 l5c2r0
              · exact close55 aux1c0 aux3c0 aux5c0 aux7c0 aux8c1 l5c3r0
              · exact close56 aux1c0 aux3c0 aux5c0 aux7c0 aux8c1 l5c4r0
              · exact close57 aux1c0 aux3c0 aux5c0 aux7c0 aux8c1 l5c5r0
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close58 aux1c0 aux5c0 aux8c0 l5c2r0
              · exact close59 aux1c0 aux5c0 aux8c0 l5c3r0
              · exact close60 aux1c0 aux5c0 aux8c0 l5c4r0
              · exact close61 aux1c0 aux5c0 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close62 aux3c0 aux5c0 aux7c1 aux8c1 l5c2r0
              · exact close63 aux3c0 aux5c0 aux7c1 aux8c1 l5c3r0
              · exact close64 aux3c0 aux5c0 aux7c1 aux8c1 l5c4r0
              · exact close65 aux3c0 aux5c0 aux7c1 aux8c1 l5c5r0
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close66 aux1c0 aux3c0 aux4c1 aux5c1 aux7c0 aux8c0 l5c2r0
                · exact close67 aux1c0 aux3c0 aux4c1 aux5c1 aux7c0 aux8c0 l5c3r0
                · exact close68 aux1c0 aux3c0 aux4c1 aux5c1 aux7c0 aux8c0 l5c4r0
                · exact close69 aux1c0 aux3c0 aux4c1 aux5c1 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close70 aux1c0 aux3c0 aux4c1 aux5c1 aux6c0 aux7c0 aux8c1 l5c2r0
                · exact close71 aux1c0 aux3c0 aux4c1 aux5c1 aux6c0 aux7c0 aux8c1 l5c3r0
                · exact close72 aux1c0 aux3c0 aux4c1 aux5c1 aux6c0 aux7c0 aux8c1 l5c4r0
                · exact close73 aux1c0 aux3c0 aux4c1 aux5c1 aux6c0 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close74 aux1c0 aux4c1 aux5c1 aux8c0 l5c2r0
                · exact close75 aux1c0 aux4c1 aux5c1 aux8c0 l5c3r0
                · exact close76 aux1c0 aux4c1 aux5c1 aux8c0 l5c4r0
                · exact close77 aux1c0 aux4c1 aux5c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close78 aux1c0 aux4c1 aux5c1 aux7c1 aux8c1 l5c2r0
                · exact close79 aux1c0 aux4c1 aux5c1 aux7c1 aux8c1 l5c3r0
                · exact close80 aux1c0 aux4c1 aux5c1 aux7c1 aux8c1 l5c4r0
                · exact close81 aux1c0 aux4c1 aux5c1 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close82 aux1c0 aux3c0 aux6c1 aux7c0 aux8c0 l5c2r0
                · exact close83 aux1c0 aux3c0 aux6c1 aux7c0 aux8c0 l5c3r0
                · exact close84 aux1c0 aux3c0 aux6c1 aux7c0 aux8c0 l5c4r0
                · exact close85 aux1c0 aux3c0 aux6c1 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close86 aux1c0 aux3c0 aux4c1 aux5c1 aux7c0 aux8c1 l5c2r0
                · exact close87 aux1c0 aux3c0 aux4c1 aux5c1 aux7c0 aux8c1 l5c3r0
                · exact close88 aux1c0 aux3c0 aux4c1 aux5c1 aux7c0 aux8c1 l5c4r0
                · exact close89 aux1c0 aux3c0 aux4c1 aux5c1 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close90 aux1c0 aux3c0 aux6c1 aux7c1 aux8c0 l5c2r0
                · exact close91 aux1c0 aux3c0 aux6c1 aux7c1 aux8c0 l5c3r0
                · exact close92 aux1c0 aux3c0 aux6c1 aux7c1 aux8c0 l5c4r0
                · exact close93 aux1c0 aux3c0 aux6c1 aux7c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close94 aux1c0 aux3c0 aux4c1 aux6c1 aux7c1 aux8c1 l5c2r0
                · exact close95 aux1c0 aux3c0 aux4c1 aux6c1 aux7c1 aux8c1 l5c3r0
                · exact close96 aux1c0 aux3c0 aux4c1 aux6c1 aux7c1 aux8c1 l5c4r0
                · exact close97 aux1c0 aux3c0 aux4c1 aux6c1 aux7c1 aux8c1 l5c5r0
    · rcases aux4c with aux4c0 | aux4c1
      · rcases aux5c with aux5c0 | aux5c1
        · rcases aux7c with aux7c0 | aux7c1
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close98 aux4c0 aux5c0 aux8c0 l5c2r0
              · exact close99 aux4c0 aux5c0 aux8c0 l5c3r0
              · exact close100 aux4c0 aux5c0 aux8c0 l5c4r0
              · exact close101 aux4c0 aux5c0 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close102 aux1c0 aux4c0 aux5c0 aux7c0 aux8c1 l5c2r0
              · exact close103 aux1c0 aux4c0 aux5c0 aux7c0 aux8c1 l5c3r0
              · exact close104 aux1c0 aux4c0 aux5c0 aux7c0 aux8c1 l5c4r0
              · exact close105 aux1c0 aux4c0 aux5c0 aux7c0 aux8c1 l5c5r0
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close10 aux1c0 aux4c0 aux5c0 aux8c0 l5c2r0
              · exact close11 aux1c0 aux4c0 aux5c0 aux8c0 l5c3r0
              · exact close12 aux1c0 aux4c0 aux5c0 aux8c0 l5c4r0
              · exact close13 aux1c0 aux4c0 aux5c0 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close106 aux1c0 aux4c0 aux5c0 aux7c1 aux8c1 l5c2r0
              · exact close107 aux4c0 aux5c0 aux7c1 aux8c1 l5c3r0
              · exact close108 aux4c0 aux5c0 aux7c1 aux8c1 l5c4r0
              · exact close109 aux4c0 aux5c0 aux7c1 aux8c1 l5c5r0
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close110 aux4c0 aux5c1 aux6c0 aux7c0 aux8c0 l5c2r0
                · exact close111 aux4c0 aux5c1 aux6c0 aux7c0 aux8c0 l5c3r0
                · exact close112 aux4c0 aux5c1 aux6c0 aux7c0 aux8c0 l5c4r0
                · exact close113 aux4c0 aux5c1 aux6c0 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close114 aux4c0 aux5c1 aux6c0 aux7c0 aux8c1 l5c2r0
                · exact close115 aux4c0 aux5c1 aux6c0 aux7c0 aux8c1 l5c3r0
                · exact close116 aux4c0 aux5c1 aux6c0 aux7c0 aux8c1 l5c4r0
                · exact close117 aux4c0 aux5c1 aux6c0 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close118 aux4c0 aux5c1 aux6c0 aux8c0 l5c2r0
                · exact close119 aux4c0 aux5c1 aux6c0 aux8c0 l5c3r0
                · exact close120 aux4c0 aux5c1 aux6c0 aux8c0 l5c4r0
                · exact close121 aux4c0 aux5c1 aux6c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close122 aux4c0 aux5c1 aux7c1 aux8c1 l5c2r0
                · exact close123 aux4c0 aux5c1 aux7c1 aux8c1 l5c3r0
                · exact close124 aux4c0 aux5c1 aux7c1 aux8c1 l5c4r0
                · exact close125 aux4c0 aux5c1 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close126 aux1c0 aux4c0 aux5c1 aux7c0 aux8c0 l5c2r0
                · exact close127 aux1c0 aux4c0 aux5c1 aux7c0 aux8c0 l5c3r0
                · exact close128 aux1c0 aux4c0 aux5c1 aux7c0 aux8c0 l5c4r0
                · exact close129 aux1c0 aux4c0 aux5c1 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close130 aux1c0 aux4c0 aux5c1 aux7c0 aux8c1 l5c2r0
                · exact close131 aux1c0 aux4c0 aux5c1 aux7c0 aux8c1 l5c3r0
                · exact close132 aux1c0 aux4c0 aux5c1 aux7c0 aux8c1 l5c4r0
                · exact close133 aux1c0 aux4c0 aux5c1 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close134 aux1c0 aux4c0 aux5c1 aux8c0 l5c2r0
                · exact close135 aux1c0 aux4c0 aux5c1 aux8c0 l5c3r0
                · exact close136 aux1c0 aux4c0 aux5c1 aux8c0 l5c4r0
                · exact close137 aux1c0 aux4c0 aux5c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close46 aux1c0 aux4c0 aux5c1 aux7c1 aux8c1 l5c2r0
                · exact close47 aux1c0 aux4c0 aux5c1 aux7c1 aux8c1 l5c3r0
                · exact close138 aux4c0 aux5c1 aux6c1 aux7c1 aux8c1 l5c4r0
                · exact close49 aux1c0 aux4c0 aux5c1 aux7c1 aux8c1 l5c5r0
      · rcases aux5c with aux5c0 | aux5c1
        · rcases aux7c with aux7c0 | aux7c1
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close139 aux1c0 aux5c0 aux7c0 aux8c0 l5c2r0
              · exact close140 aux1c0 aux5c0 aux7c0 aux8c0 l5c3r0
              · exact close141 aux1c0 aux5c0 aux7c0 aux8c0 l5c4r0
              · exact close142 aux1c0 aux5c0 aux7c0 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close143 aux1c0 aux3c1 aux5c0 aux7c0 aux8c1 l5c2r0
              · exact close144 aux1c0 aux3c1 aux5c0 aux7c0 aux8c1 l5c3r0
              · exact close145 aux1c0 aux5c0 aux7c0 aux8c1 l5c4r0
              · exact close146 aux1c0 aux3c1 aux5c0 aux7c0 aux8c1 l5c5r0
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close147 aux1c0 aux3c1 aux5c0 aux7c1 aux8c0 l5c2r0
              · exact close148 aux1c0 aux3c1 aux5c0 aux7c1 aux8c0 l5c3r0
              · exact close149 aux1c0 aux3c1 aux5c0 aux7c1 aux8c0 l5c4r0
              · exact close150 aux1c0 aux3c1 aux5c0 aux7c1 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close151 aux1c0 aux3c1 aux4c1 aux5c0 aux7c1 aux8c1 l5c2r0
              · exact close152 aux1c0 aux3c1 aux4c1 aux7c1 aux8c1 l5c3r0
              · exact close153 aux1c0 aux3c1 aux4c1 aux5c0 aux7c1 aux8c1 l5c4r0
              · exact close154 aux1c0 aux3c1 aux4c1 aux7c1 aux8c1 l5c5r0
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close155 aux1c0 aux3c1 aux4c1 aux5c1 aux8c0 l5c2r0
                · exact close156 aux1c0 aux3c1 aux4c1 aux5c1 aux8c0 l5c3r0
                · exact close157 aux1c0 aux3c1 aux4c1 aux5c1 aux8c0 l5c4r0
                · exact close158 aux1c0 aux3c1 aux4c1 aux5c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close159 aux1c0 aux4c1 aux5c1 aux6c0 aux7c0 aux8c1 l5c2r0
                · exact close160 aux1c0 aux4c1 aux5c1 aux6c0 aux7c0 aux8c1 l5c3r0
                · exact close161 aux1c0 aux4c1 aux5c1 aux6c0 aux7c0 aux8c1 l5c4r0
                · exact close162 aux1c0 aux4c1 aux5c1 aux6c0 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close163 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c0 l5c2r0
                · exact close164 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c0 l5c3r0
                · exact close165 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c0 l5c4r0
                · exact close166 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close167 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c1 l5c2r0
                · exact close168 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c1 l5c3r0
                · exact close169 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c1 l5c4r0
                · exact close170 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close155 aux1c0 aux3c1 aux4c1 aux5c1 aux8c0 l5c2r0
                · exact close156 aux1c0 aux3c1 aux4c1 aux5c1 aux8c0 l5c3r0
                · exact close157 aux1c0 aux3c1 aux4c1 aux5c1 aux8c0 l5c4r0
                · exact close171 aux1c0 aux4c1 aux5c1 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close172 aux1c0 aux4c1 aux5c1 aux7c0 aux8c1 l5c2r0
                · exact close173 aux1c0 aux4c1 aux5c1 aux7c0 aux8c1 l5c3r0
                · exact close174 aux1c0 aux4c1 aux5c1 aux7c0 aux8c1 l5c4r0
                · exact close175 aux1c0 aux4c1 aux5c1 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close163 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c0 l5c2r0
                · exact close164 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c0 l5c3r0
                · exact close165 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c0 l5c4r0
                · exact close166 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close176 aux1c0 aux4c1 aux5c1 aux6c1 aux7c1 aux8c1 l5c2r0
                · exact close177 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c1 l5c3r0
                · exact close169 aux1c0 aux3c1 aux4c1 aux5c1 aux7c1 aux8c1 l5c4r0
                · exact close178 aux1c0 aux4c1 aux5c1 aux6c1 aux7c1 aux8c1 l5c5r0
  · rcases aux3c with aux3c0 | aux3c1
    · rcases aux4c with aux4c0 | aux4c1
      · rcases aux5c with aux5c0 | aux5c1
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close179 aux1c1 aux3c0 aux4c0 aux5c0 aux7c0 aux8c0 l5c2r0
                · exact close180 aux1c1 aux3c0 aux4c0 aux5c0 aux7c0 aux8c0 l5c3r0
                · exact close181 aux1c1 aux3c0 aux4c0 aux5c0 aux7c0 aux8c0 l5c4r0
                · exact close182 aux1c1 aux3c0 aux4c0 aux5c0 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close183 aux3c0 aux4c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c2r0
                · exact close184 aux3c0 aux4c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c3r0
                · exact close185 aux3c0 aux4c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c4r0
                · exact close186 aux3c0 aux4c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close187 aux1c1 aux3c0 aux4c0 aux5c0 aux8c0 l5c2r0
                · exact close188 aux1c1 aux3c0 aux4c0 aux5c0 aux8c0 l5c3r0
                · exact close189 aux1c1 aux3c0 aux4c0 aux5c0 aux8c0 l5c4r0
                · exact close190 aux1c1 aux3c0 aux4c0 aux5c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close191 aux4c0 aux5c0 aux7c1 aux8c1 l5c2r0
                · exact close192 aux4c0 aux5c0 aux7c1 aux8c1 l5c3r0
                · exact close193 aux4c0 aux5c0 aux7c1 aux8c1 l5c4r0
                · exact close194 aux4c0 aux5c0 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close195 aux1c1 aux3c0 aux4c0 aux5c0 aux6c1 aux7c0 aux8c0 l5c2r0
                · exact close196 aux1c1 aux3c0 aux4c0 aux5c0 aux6c1 aux7c0 aux8c0 l5c3r0
                · exact close197 aux1c1 aux3c0 aux4c0 aux5c0 aux6c1 aux7c0 aux8c0 l5c4r0
                · exact close198 aux1c1 aux3c0 aux4c0 aux5c0 aux6c1 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close199 aux3c0 aux5c0 aux6c1 aux7c0 aux8c1 l5c2r0
                · exact close200 aux3c0 aux5c0 aux6c1 aux7c0 aux8c1 l5c3r0
                · exact close201 aux3c0 aux5c0 aux6c1 aux7c0 aux8c1 l5c4r0
                · exact close202 aux3c0 aux5c0 aux6c1 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close203 aux1c1 aux3c0 aux4c0 aux5c0 aux6c1 aux8c0 l5c2r0
                · exact close204 aux1c1 aux3c0 aux4c0 aux5c0 aux6c1 aux8c0 l5c3r0
                · exact close205 aux1c1 aux3c0 aux4c0 aux5c0 aux6c1 aux8c0 l5c4r0
                · exact close206 aux1c1 aux3c0 aux4c0 aux5c0 aux6c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close207 aux1c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c2r0
                · exact close208 aux1c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c3r0
                · exact close209 aux1c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c4r0
                · exact close210 aux1c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c5r0
        · rcases aux7c with aux7c0 | aux7c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close211 aux1c1 aux4c0 aux5c1 aux7c0 l5c2r0
            · exact close212 aux1c1 aux4c0 aux5c1 aux7c0 l5c3r0
            · exact close213 aux1c1 aux4c0 aux5c1 aux7c0 l5c4r0
            · exact close214 aux1c1 aux4c0 aux5c1 aux7c0 l5c5r0
          · rcases aux8c with aux8c0 | aux8c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close215 aux1c1 aux4c0 aux5c1 aux8c0 l5c2r0
              · exact close216 aux1c1 aux4c0 aux5c1 aux8c0 l5c3r0
              · exact close217 aux1c1 aux4c0 aux5c1 aux8c0 l5c4r0
              · exact close218 aux1c1 aux4c0 aux5c1 aux8c0 l5c5r0
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close219 aux1c1 aux4c0 aux5c1 aux7c1 aux8c1 l5c2r0
              · exact close220 aux1c1 aux4c0 aux5c1 aux7c1 aux8c1 l5c3r0
              · exact close221 aux1c1 aux4c0 aux5c1 aux7c1 aux8c1 l5c4r0
              · exact close222 aux1c1 aux4c0 aux5c1 aux7c1 aux8c1 l5c5r0
      · rcases aux5c with aux5c0 | aux5c1
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close223 aux3c0 aux5c0 aux6c0 aux7c0 aux8c0 l5c2r0
                · exact close224 aux3c0 aux5c0 aux6c0 aux7c0 aux8c0 l5c3r0
                · exact close225 aux3c0 aux5c0 aux6c0 aux7c0 aux8c0 l5c4r0
                · exact close226 aux3c0 aux5c0 aux6c0 aux7c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close227 aux3c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c2r0
                · exact close228 aux3c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c3r0
                · exact close229 aux3c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c4r0
                · exact close230 aux3c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close231 aux5c0 aux6c0 aux8c0 l5c2r0
                · exact close232 aux5c0 aux6c0 aux8c0 l5c3r0
                · exact close233 aux5c0 aux6c0 aux8c0 l5c4r0
                · exact close234 aux5c0 aux6c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close235 aux1c1 aux3c0 aux5c0 aux7c1 aux8c1 l5c2r0
                · exact close236 aux1c1 aux3c0 aux5c0 aux7c1 aux8c1 l5c3r0
                · exact close237 aux1c1 aux3c0 aux5c0 aux7c1 aux8c1 l5c4r0
                · exact close238 aux1c1 aux3c0 aux5c0 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close239 aux1c1 aux3c0 aux5c0 aux6c1 aux8c0 l5c2r0
                · exact close240 aux1c1 aux3c0 aux5c0 aux6c1 aux8c0 l5c3r0
                · exact close241 aux1c1 aux3c0 aux5c0 aux6c1 aux8c0 l5c4r0
                · exact close242 aux1c1 aux3c0 aux5c0 aux6c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close199 aux3c0 aux5c0 aux6c1 aux7c0 aux8c1 l5c2r0
                · exact close200 aux3c0 aux5c0 aux6c1 aux7c0 aux8c1 l5c3r0
                · exact close201 aux3c0 aux5c0 aux6c1 aux7c0 aux8c1 l5c4r0
                · exact close202 aux3c0 aux5c0 aux6c1 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close243 aux1c1 aux3c0 aux5c0 aux6c1 aux7c1 aux8c0 l5c2r0
                · exact close244 aux1c1 aux3c0 aux5c0 aux6c1 aux7c1 aux8c0 l5c3r0
                · exact close245 aux1c1 aux3c0 aux5c0 aux6c1 aux7c1 aux8c0 l5c4r0
                · exact close246 aux1c1 aux3c0 aux5c0 aux6c1 aux7c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close247 aux3c0 aux5c0 aux6c1 aux7c1 aux8c1 l5c2r0
                · exact close248 aux3c0 aux5c0 aux6c1 aux7c1 aux8c1 l5c3r0
                · exact close249 aux3c0 aux5c0 aux6c1 aux7c1 aux8c1 l5c4r0
                · exact close250 aux3c0 aux5c0 aux6c1 aux7c1 aux8c1 l5c5r0
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close251 aux1c1 aux3c0 aux4c1 aux5c1 aux6c0 aux7c0 l5c2r0
              · exact close252 aux1c1 aux3c0 aux4c1 aux5c1 aux6c0 aux7c0 l5c3r0
              · exact close253 aux1c1 aux3c0 aux4c1 aux5c1 aux6c0 aux7c0 l5c4r0
              · exact close254 aux1c1 aux3c0 aux4c1 aux5c1 aux6c0 aux7c0 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close255 aux4c1 aux5c1 aux6c0 aux8c0 l5c2r0
                · exact close256 aux4c1 aux5c1 aux6c0 aux8c0 l5c3r0
                · exact close257 aux4c1 aux5c1 aux6c0 aux8c0 l5c4r0
                · exact close258 aux4c1 aux5c1 aux6c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close259 aux4c1 aux5c1 aux6c0 aux7c1 aux8c1 l5c2r0
                · exact close260 aux4c1 aux5c1 aux6c0 aux7c1 aux8c1 l5c3r0
                · exact close261 aux4c1 aux5c1 aux6c0 aux7c1 aux8c1 l5c4r0
                · exact close262 aux4c1 aux5c1 aux6c0 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
              · exact close0 l5c0r0
              · exact close1 l5c1r0
              · exact close263 aux1c1 aux3c0 aux4c1 aux5c1 aux7c0 l5c2r0
              · exact close264 aux1c1 aux3c0 aux4c1 aux5c1 aux7c0 l5c3r0
              · exact close265 aux1c1 aux3c0 aux4c1 aux5c1 aux7c0 l5c4r0
              · exact close266 aux1c1 aux3c0 aux4c1 aux5c1 aux7c0 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close267 aux3c0 aux6c1 aux7c1 aux8c0 l5c2r0
                · exact close268 aux3c0 aux6c1 aux7c1 aux8c0 l5c3r0
                · exact close269 aux3c0 aux6c1 aux7c1 aux8c0 l5c4r0
                · exact close270 aux3c0 aux6c1 aux7c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close271 aux1c1 aux3c0 aux4c1 aux5c1 aux7c1 aux8c1 l5c2r0
                · exact close272 aux1c1 aux3c0 aux4c1 aux5c1 aux7c1 aux8c1 l5c3r0
                · exact close273 aux1c1 aux3c0 aux4c1 aux5c1 aux7c1 aux8c1 l5c4r0
                · exact close274 aux1c1 aux3c0 aux4c1 aux5c1 aux7c1 aux8c1 l5c5r0
    · rcases aux4c with aux4c0 | aux4c1
      · rcases aux5c with aux5c0 | aux5c1
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close275 aux1c1 aux4c0 aux5c0 aux8c0 l5c2r0
                · exact close276 aux1c1 aux4c0 aux5c0 aux8c0 l5c3r0
                · exact close277 aux1c1 aux4c0 aux5c0 aux8c0 l5c4r0
                · exact close278 aux1c1 aux4c0 aux5c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close279 aux3c1 aux4c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c2r0
                · exact close280 aux3c1 aux4c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c3r0
                · exact close281 aux3c1 aux4c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c4r0
                · exact close282 aux3c1 aux4c0 aux5c0 aux6c0 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close275 aux1c1 aux4c0 aux5c0 aux8c0 l5c2r0
                · exact close276 aux1c1 aux4c0 aux5c0 aux8c0 l5c3r0
                · exact close277 aux1c1 aux4c0 aux5c0 aux8c0 l5c4r0
                · exact close278 aux1c1 aux4c0 aux5c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close283 aux1c1 aux3c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c2r0
                · exact close284 aux1c1 aux3c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c3r0
                · exact close285 aux1c1 aux3c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c4r0
                · exact close286 aux1c1 aux3c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close275 aux1c1 aux4c0 aux5c0 aux8c0 l5c2r0
                · exact close287 aux4c0 aux5c0 aux6c1 aux8c0 l5c3r0
                · exact close288 aux4c0 aux5c0 aux6c1 aux8c0 l5c4r0
                · exact close278 aux1c1 aux4c0 aux5c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close289 aux3c1 aux5c0 aux6c1 aux7c0 aux8c1 l5c2r0
                · exact close290 aux3c1 aux5c0 aux6c1 aux7c0 aux8c1 l5c3r0
                · exact close291 aux3c1 aux5c0 aux6c1 aux7c0 aux8c1 l5c4r0
                · exact close292 aux3c1 aux5c0 aux6c1 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close275 aux1c1 aux4c0 aux5c0 aux8c0 l5c2r0
                · exact close276 aux1c1 aux4c0 aux5c0 aux8c0 l5c3r0
                · exact close277 aux1c1 aux4c0 aux5c0 aux8c0 l5c4r0
                · exact close278 aux1c1 aux4c0 aux5c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close283 aux1c1 aux3c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c2r0
                · exact close284 aux1c1 aux3c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c3r0
                · exact close285 aux1c1 aux3c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c4r0
                · exact close286 aux1c1 aux3c1 aux4c0 aux5c0 aux7c1 aux8c1 l5c5r0
        · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
          · exact close0 l5c0r0
          · exact close1 l5c1r0
          · exact close293 aux1c1 aux3c1 aux4c0 aux5c1 l5c2r0
          · exact close294 aux1c1 aux3c1 aux4c0 aux5c1 l5c3r0
          · exact close295 aux1c1 aux3c1 aux4c0 aux5c1 l5c4r0
          · exact close296 aux1c1 aux3c1 aux4c0 aux5c1 l5c5r0
      · rcases aux5c with aux5c0 | aux5c1
        · rcases aux6c with aux6c0 | aux6c1
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close297 aux3c1 aux5c0 aux6c0 aux8c0 l5c2r0
                · exact close298 aux3c1 aux5c0 aux6c0 aux8c0 l5c3r0
                · exact close299 aux3c1 aux5c0 aux6c0 aux8c0 l5c4r0
                · exact close300 aux3c1 aux5c0 aux6c0 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close301 aux5c0 aux6c0 aux7c0 aux8c1 l5c2r0
                · exact close302 aux3c1 aux5c0 aux6c0 aux7c0 aux8c1 l5c3r0
                · exact close303 aux5c0 aux6c0 aux7c0 aux8c1 l5c4r0
                · exact close304 aux3c1 aux5c0 aux6c0 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close305 aux3c1 aux5c0 aux6c0 aux7c1 aux8c0 l5c2r0
                · exact close306 aux3c1 aux5c0 aux6c0 aux7c1 aux8c0 l5c3r0
                · exact close307 aux3c1 aux5c0 aux6c0 aux7c1 aux8c0 l5c4r0
                · exact close308 aux3c1 aux5c0 aux6c0 aux7c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close309 aux1c1 aux3c1 aux5c0 aux7c1 aux8c1 l5c2r0
                · exact close310 aux1c1 aux3c1 aux5c0 aux7c1 aux8c1 l5c3r0
                · exact close311 aux1c1 aux3c1 aux5c0 aux7c1 aux8c1 l5c4r0
                · exact close312 aux1c1 aux3c1 aux5c0 aux7c1 aux8c1 l5c5r0
          · rcases aux7c with aux7c0 | aux7c1
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close313 aux1c1 aux5c0 aux6c1 aux8c0 l5c2r0
                · exact close314 aux1c1 aux5c0 aux6c1 aux8c0 l5c3r0
                · exact close315 aux1c1 aux5c0 aux6c1 aux8c0 l5c4r0
                · exact close316 aux1c1 aux5c0 aux6c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close289 aux3c1 aux5c0 aux6c1 aux7c0 aux8c1 l5c2r0
                · exact close290 aux3c1 aux5c0 aux6c1 aux7c0 aux8c1 l5c3r0
                · exact close291 aux3c1 aux5c0 aux6c1 aux7c0 aux8c1 l5c4r0
                · exact close292 aux3c1 aux5c0 aux6c1 aux7c0 aux8c1 l5c5r0
            · rcases aux8c with aux8c0 | aux8c1
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close317 aux1c1 aux5c0 aux6c1 aux7c1 aux8c0 l5c2r0
                · exact close318 aux1c1 aux5c0 aux6c1 aux7c1 aux8c0 l5c3r0
                · exact close319 aux1c1 aux5c0 aux6c1 aux7c1 aux8c0 l5c4r0
                · exact close320 aux1c1 aux5c0 aux6c1 aux7c1 aux8c0 l5c5r0
              · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
                · exact close0 l5c0r0
                · exact close1 l5c1r0
                · exact close321 aux1c1 aux3c1 aux5c0 aux6c1 aux7c1 aux8c1 l5c2r0
                · exact close322 aux1c1 aux3c1 aux5c0 aux6c1 aux7c1 aux8c1 l5c3r0
                · exact close323 aux1c1 aux3c1 aux5c0 aux6c1 aux7c1 aux8c1 l5c4r0
                · exact close324 aux1c1 aux3c1 aux5c0 aux6c1 aux7c1 aux8c1 l5c5r0
        · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
          · exact close0 l5c0r0
          · exact close1 l5c1r0
          · exact close325 aux1c1 aux3c1 aux4c1 aux5c1 l5c2r0
          · exact close326 aux1c1 aux3c1 aux4c1 aux5c1 l5c3r0
          · exact close327 aux1c1 aux3c1 aux4c1 aux5c1 l5c4r0
          · exact close328 aux1c1 aux3c1 aux4c1 aux5c1 l5c5r0

theorem core_total_Pnon («t» «l» «a» «h» «ph» «eps» «k» «r» «E» «xi» «d1» «dy» «dp» «dz» «d2» «B» «n0» «n1» «n3» «exceptional» «wf» «z9» «z10» : ℚ)
    (h0 : («wf» ≤ (5538540 : ℚ)))
    (h1 : («n0» ≥ (0 : ℚ)))
    (h2 : («n0» ≤ (3499 : ℚ)))
    (h3 : («n1» ≥ (0 : ℚ)))
    (h4 : («exceptional» ≥ (0 : ℚ)))
    (h5 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h6 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h7 : («eps» = (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))))
    (h8 : («wf» = («t» + (5242874 : ℚ))))
    (h9 : («n1» ≤ («t» + (6999 : ℚ))))
    (h10 : («n3» > (0 : ℚ)))
    (h11 : (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + ((2 : ℚ) * «dp») + «d1» + (((9 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-3 : ℚ) * «exceptional») + ((-15 : ℚ) * «n3»)))))
    (h12 : ((((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) + ((2 : ℚ) * ((524288 : ℚ) - «B» - «dz»))) ≤ (((4 : ℚ) * «k») + «dp» + «d2» + (((14 : ℚ) * «n0») + ((14 : ℚ) * «n1») + ((0 : ℚ) * «exceptional») + ((-20 : ℚ) * «n3»)))))
    (h13 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)))
    (h14 : ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)))
    (h15 : ((((4 : ℚ) * «dz») + ((2 : ℚ) * «d2»)) ≤ «d1»))
    (h16 : ((«dp» + «r») ≤ («dy» + (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ)))))))
    (h17 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h18 : ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)))
    (h19 : (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r»))
    (h20 : («E» ≤ (max (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) (((2 : ℚ) * «r») + «ph» + (max ((«a» + «h») / (2 : ℚ)) («ph» + (1 : ℚ)))))))
    (h21 : («a» ≤ «t»))
    (h22 : («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))))
    (h23 : («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))))
    (h24 : («l» = («n0» + «n1»)))
    (h25 : («ph» = («d1» + ((2 : ℚ) * «dy»))))
    (h26 : («xi» = (max (0 : ℚ) (max ((«a» + ((4 : ℚ) * «eps»)) - «t») ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»)))))
    : False := by
  let aux0 : ℚ := (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))
  have aux0a : ((0 : ℚ) ≤ aux0) := le_max_left _ _
  let aux1 : ℚ := (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
  have aux1a : (((«t» / (2 : ℚ)) - (2 : ℚ)) ≤ aux1) := le_max_left _ _
  have aux1b : (((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) ≤ aux1) := le_max_right _ _
  have aux1c : aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)) ∨ aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) := max_choice _ _
  let aux2 : ℚ := (max ((«a» + «h») / (2 : ℚ)) («ph» + (1 : ℚ)))
  have aux2a : (((«a» + «h») / (2 : ℚ)) ≤ aux2) := le_max_left _ _
  have aux2b : ((«ph» + (1 : ℚ)) ≤ aux2) := le_max_right _ _
  have aux2c : aux2 = ((«a» + «h») / (2 : ℚ)) ∨ aux2 = («ph» + (1 : ℚ)) := max_choice _ _
  let aux3 : ℚ := (max (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) (((2 : ℚ) * «r») + «ph» + aux2))
  have aux3c : aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) ∨ aux3 = (((2 : ℚ) * «r») + «ph» + aux2) := max_choice _ _
  let aux4 : ℚ := (max ((«a» + ((4 : ℚ) * «eps»)) - «t») ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))
  have aux4a : (((«a» + ((4 : ℚ) * «eps»)) - «t») ≤ aux4) := le_max_left _ _
  have aux4b : (((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t») ≤ aux4) := le_max_right _ _
  have aux4c : aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t») ∨ aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t») := max_choice _ _
  let aux5 : ℚ := (max (0 : ℚ) aux4)
  have aux5b : (aux4 ≤ aux5) := le_max_right _ _
  have aux5c : aux5 = (0 : ℚ) ∨ aux5 = aux4 := max_choice _ _
  change («wf» ≤ (5538540 : ℚ)) at h0
  have l0r0 : («wf» ≤ (5538540 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≥ (0 : ℚ)) at h1
  have l1r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («n0» ≤ (3499 : ℚ)) at h2
  have l2r0 : («n0» ≤ (3499 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change («n1» ≥ (0 : ℚ)) at h3
  have l3r0 : («n1» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change («exceptional» ≥ (0 : ℚ)) at h4
  have l4r0 : («exceptional» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h5
  have l5r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h6
  have l6 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change («eps» = aux0) at h7
  have l7r0 : («eps» = aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change («wf» = («t» + (5242874 : ℚ))) at h8
  have l8r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change («n1» ≤ («t» + (6999 : ℚ))) at h9
  have l9r0 : («n1» ≤ («t» + (6999 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change («n3» > (0 : ℚ)) at h10
  have l10r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + ((2 : ℚ) * «dp») + «d1» + (((9 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-3 : ℚ) * «exceptional») + ((-15 : ℚ) * «n3»)))) at h11
  have l11r0 : (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + ((2 : ℚ) * «dp») + «d1» + (((9 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-3 : ℚ) * «exceptional») + ((-15 : ℚ) * «n3»)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change ((((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) + ((2 : ℚ) * ((524288 : ℚ) - «B» - «dz»))) ≤ (((4 : ℚ) * «k») + «dp» + «d2» + (((14 : ℚ) * «n0») + ((14 : ℚ) * «n1») + ((0 : ℚ) * «exceptional») + ((-20 : ℚ) * «n3»)))) at h12
  have l12r0 : ((((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) + ((2 : ℚ) * ((524288 : ℚ) - «B» - «dz»))) ≤ (((4 : ℚ) * «k») + «dp» + «d2» + (((14 : ℚ) * «n0») + ((14 : ℚ) * «n1») + ((0 : ℚ) * «exceptional») + ((-20 : ℚ) * «n3»)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) at h13
  have l13r0 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)) at h14
  have l14r0 : ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change ((((4 : ℚ) * «dz») + ((2 : ℚ) * «d2»)) ≤ «d1») at h15
  have l15r0 : ((((4 : ℚ) * «dz») + ((2 : ℚ) * «d2»)) ≤ «d1») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change ((«dp» + «r») ≤ («dy» + aux1)) at h16
  have l16r0 : ((«dp» + «r») ≤ («dy» + aux1)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change ((«h» + (2 : ℚ)) ≤ «t») at h17
  have l17r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)) at h18
  have l18r0 : ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r») at h19
  have l19r0 : (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change («E» ≤ aux3) at h20
  have l20r0 : («E» ≤ aux3) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change («a» ≤ «t») at h21
  have l21r0 : («a» ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))) at h22
  have l22r0 : («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))) at h23
  have l23r0 : («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  change («l» = («n0» + «n1»)) at h24
  have l24r0 : («l» = («n0» + «n1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h24
  change («ph» = («d1» + ((2 : ℚ) * «dy»))) at h25
  have l25r0 : («ph» = («d1» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h25
  change («xi» = aux5) at h26
  have l26r0 : («xi» = aux5) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h26
  have close0 (l6c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l2r0, l5r0, l6c0r0, l8r0, l9r0]
  have close1 (l6c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l2r0, l5r0, l6c1r0, l8r0, l9r0]
  have close2 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close3 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c0, aux4a, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close4 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close5 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c0, aux4a, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close6 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l8r0]
  have close7 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l8r0]
  have close8 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c4r0, l8r0]
  have close9 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l8r0]
  have close10 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, aux3c1, aux4b, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close11 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, aux3c1, aux4b, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close12 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c1, aux4a, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close13 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, aux3c1, aux4b, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close14 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c0, aux3c1, aux4c0, aux5c1, l10r0, l11r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l8r0]
  have close15 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c0, aux3c1, aux4c0, aux5c1, l10r0, l11r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l8r0]
  have close16 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c0, aux3c1, aux4c0, aux5c1, l10r0, l11r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l8r0]
  have close17 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c0, aux3c1, aux4c0, aux5c1, l10r0, l11r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l8r0]
  have close18 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux4a, aux4c1, l7r0]
  have close19 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close20 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close21 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close22 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close23 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l8r0]
  have close24 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close25 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c4r0, l8r0]
  have close26 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l8r0]
  have close27 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close28 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close29 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close30 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close31 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close32 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close33 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close34 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close35 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close36 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close37 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close38 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close39 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close40 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close41 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close42 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close43 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close44 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close45 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close46 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close47 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close48 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close49 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux3c0, aux4b, aux4c0, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close50 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close51 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l8r0]
  have close52 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l8r0]
  have close53 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c4r0, l8r0]
  have close54 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l8r0]
  have close55 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4b, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close56 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4b, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close57 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4b, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close58 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4c1, aux5c1, l10r0, l12r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close59 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close60 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close61 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close62 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close63 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close64 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close65 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close66 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4c0, aux5c1, l10r0, l11r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l8r0]
  have close67 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4c0, aux5c1, l10r0, l11r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l8r0]
  have close68 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4c0, aux5c1, l10r0, l11r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l8r0]
  have close69 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4c0, aux5c1, l10r0, l11r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l8r0]
  have close70 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4b, aux5b, aux5c0, l10r0, l11r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close71 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4b, aux5b, aux5c0, l10r0, l11r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close72 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4b, aux5b, aux5c0, l10r0, l11r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close73 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4b, aux5b, aux5c0, l10r0, l11r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close74 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4c1, aux5c1, l10r0, l11r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close75 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4c1, aux5c1, l10r0, l11r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close76 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4c1, aux5c1, l10r0, l11r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close77 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4c1, aux5c1, l10r0, l11r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close78 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2a, aux2c1, aux3c0, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l8r0]
  have close79 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux3c0, aux4b, aux4c0, aux5b, aux5c0, l10r0, l12r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close80 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close81 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close82 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2a, aux2c1, aux3c0, aux4c0, aux5c1, l10r0, l12r0, l14r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close83 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close84 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close85 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close86 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4b, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close87 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close88 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close89 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4b, aux5b, aux5c0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close90 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close91 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close92 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c1, aux5c1, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close93 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c1, aux5c1, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l23r0, l24r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close94 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close95 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close96 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close97 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l12r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close98 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c2r0, l7r0, l8r0]
  have close99 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c3r0, l7r0, l8r0]
  have close100 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c4r0, l7r0, l8r0]
  have close101 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l14r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l4r0, l6c5r0, l7r0, l8r0]
  have close102 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close103 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close104 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close105 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  have close106 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c1, aux5c1, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c2r0, l7r0, l8r0]
  have close107 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c1, aux5c1, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c3r0, l7r0, l8r0]
  have close108 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c1, aux5c1, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c4r0, l7r0, l8r0]
  have close109 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c1, aux5c1, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l1r0, l20r0, l22r0, l23r0, l25r0, l26r0, l3r0, l4r0, l6c5r0, l7r0, l8r0]
  rcases aux1c with aux1c0 | aux1c1
  · rcases aux2c with aux2c0 | aux2c1
    · rcases aux4c with aux4c0 | aux4c1
      · rcases aux3c with aux3c0 | aux3c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close2 aux1c0 aux2c0 aux3c0 aux5c0 l6c2r0
            · exact close3 aux1c0 aux2c0 aux3c0 aux5c0 l6c3r0
            · exact close4 aux1c0 aux2c0 aux3c0 aux5c0 l6c4r0
            · exact close5 aux1c0 aux2c0 aux3c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close6 aux1c0 aux2c0 aux3c0 aux4c0 aux5c1 l6c2r0
            · exact close7 aux1c0 aux2c0 aux3c0 aux4c0 aux5c1 l6c3r0
            · exact close8 aux1c0 aux2c0 aux3c0 aux4c0 aux5c1 l6c4r0
            · exact close9 aux1c0 aux2c0 aux3c0 aux4c0 aux5c1 l6c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close10 aux1c0 aux2c0 aux3c1 aux5c0 l6c2r0
            · exact close11 aux1c0 aux2c0 aux3c1 aux5c0 l6c3r0
            · exact close12 aux1c0 aux2c0 aux3c1 aux5c0 l6c4r0
            · exact close13 aux1c0 aux2c0 aux3c1 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close14 aux1c0 aux2c0 aux3c1 aux4c0 aux5c1 l6c2r0
            · exact close15 aux1c0 aux2c0 aux3c1 aux4c0 aux5c1 l6c3r0
            · exact close16 aux1c0 aux2c0 aux3c1 aux4c0 aux5c1 l6c4r0
            · exact close17 aux1c0 aux2c0 aux3c1 aux4c0 aux5c1 l6c5r0
      · exact close18 aux1c0 aux2c0 aux4c1
    · rcases aux3c with aux3c0 | aux3c1
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close19 aux1c0 aux3c0 aux5c0 l6c2r0
            · exact close20 aux1c0 aux3c0 aux5c0 l6c3r0
            · exact close21 aux1c0 aux3c0 aux5c0 l6c4r0
            · exact close22 aux1c0 aux3c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close23 aux1c0 aux3c0 aux4c0 aux5c1 l6c2r0
            · exact close24 aux1c0 aux3c0 aux4c0 aux5c1 l6c3r0
            · exact close25 aux1c0 aux3c0 aux4c0 aux5c1 l6c4r0
            · exact close26 aux1c0 aux3c0 aux4c0 aux5c1 l6c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close19 aux1c0 aux3c0 aux5c0 l6c2r0
            · exact close20 aux1c0 aux3c0 aux5c0 l6c3r0
            · exact close21 aux1c0 aux3c0 aux5c0 l6c4r0
            · exact close27 aux1c0 aux3c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close28 aux1c0 aux3c0 aux4c1 aux5c1 l6c2r0
            · exact close29 aux1c0 aux3c0 aux4c1 aux5c1 l6c3r0
            · exact close30 aux1c0 aux3c0 aux4c1 aux5c1 l6c4r0
            · exact close31 aux1c0 aux3c0 aux4c1 aux5c1 l6c5r0
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close32 aux1c0 aux2c1 aux3c1 aux5c0 l6c2r0
            · exact close33 aux1c0 aux2c1 aux3c1 aux5c0 l6c3r0
            · exact close34 aux1c0 aux2c1 aux3c1 aux5c0 l6c4r0
            · exact close35 aux1c0 aux2c1 aux3c1 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close36 aux1c0 aux2c1 aux3c1 aux4c0 aux5c1 l6c2r0
            · exact close37 aux1c0 aux2c1 aux3c1 aux4c0 aux5c1 l6c3r0
            · exact close38 aux1c0 aux2c1 aux3c1 aux4c0 aux5c1 l6c4r0
            · exact close39 aux1c0 aux2c1 aux3c1 aux4c0 aux5c1 l6c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close32 aux1c0 aux2c1 aux3c1 aux5c0 l6c2r0
            · exact close40 aux1c0 aux2c1 aux3c1 aux5c0 l6c3r0
            · exact close41 aux1c0 aux2c1 aux3c1 aux5c0 l6c4r0
            · exact close42 aux1c0 aux2c1 aux3c1 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close43 aux1c0 aux2c1 aux3c1 aux4c1 aux5c1 l6c2r0
            · exact close44 aux1c0 aux2c1 aux3c1 aux4c1 aux5c1 l6c3r0
            · exact close45 aux1c0 aux2c1 aux3c1 aux4c1 aux5c1 l6c4r0
            · exact close46 aux1c0 aux2c1 aux3c1 aux4c1 aux5c1 l6c5r0
  · rcases aux2c with aux2c0 | aux2c1
    · rcases aux3c with aux3c0 | aux3c1
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close47 aux1c1 aux2c0 aux3c0 aux5c0 l6c2r0
            · exact close48 aux1c1 aux2c0 aux3c0 aux5c0 l6c3r0
            · exact close49 aux1c1 aux3c0 aux4c0 aux5c0 l6c4r0
            · exact close50 aux1c1 aux2c0 aux3c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close51 aux1c1 aux2c0 aux3c0 aux4c0 aux5c1 l6c2r0
            · exact close52 aux1c1 aux2c0 aux3c0 aux4c0 aux5c1 l6c3r0
            · exact close53 aux1c1 aux2c0 aux3c0 aux4c0 aux5c1 l6c4r0
            · exact close54 aux1c1 aux2c0 aux3c0 aux4c0 aux5c1 l6c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close47 aux1c1 aux2c0 aux3c0 aux5c0 l6c2r0
            · exact close55 aux1c1 aux2c0 aux3c0 aux5c0 l6c3r0
            · exact close56 aux1c1 aux2c0 aux3c0 aux5c0 l6c4r0
            · exact close57 aux1c1 aux2c0 aux3c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close58 aux1c1 aux2c0 aux3c0 aux4c1 aux5c1 l6c2r0
            · exact close59 aux1c1 aux2c0 aux3c0 aux4c1 aux5c1 l6c3r0
            · exact close60 aux1c1 aux2c0 aux3c0 aux4c1 aux5c1 l6c4r0
            · exact close61 aux1c1 aux2c0 aux3c0 aux4c1 aux5c1 l6c5r0
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close62 aux1c1 aux2c0 aux3c1 aux4c0 aux5c0 l6c2r0
            · exact close63 aux1c1 aux2c0 aux3c1 aux4c0 aux5c0 l6c3r0
            · exact close64 aux1c1 aux2c0 aux3c1 aux4c0 aux5c0 l6c4r0
            · exact close65 aux1c1 aux2c0 aux3c1 aux4c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close66 aux1c1 aux2c0 aux3c1 aux4c0 aux5c1 l6c2r0
            · exact close67 aux1c1 aux2c0 aux3c1 aux4c0 aux5c1 l6c3r0
            · exact close68 aux1c1 aux2c0 aux3c1 aux4c0 aux5c1 l6c4r0
            · exact close69 aux1c1 aux2c0 aux3c1 aux4c0 aux5c1 l6c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close70 aux1c1 aux2c0 aux3c1 aux5c0 l6c2r0
            · exact close71 aux1c1 aux2c0 aux3c1 aux5c0 l6c3r0
            · exact close72 aux1c1 aux2c0 aux3c1 aux5c0 l6c4r0
            · exact close73 aux1c1 aux2c0 aux3c1 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close74 aux1c1 aux2c0 aux3c1 aux4c1 aux5c1 l6c2r0
            · exact close75 aux1c1 aux2c0 aux3c1 aux4c1 aux5c1 l6c3r0
            · exact close76 aux1c1 aux2c0 aux3c1 aux4c1 aux5c1 l6c4r0
            · exact close77 aux1c1 aux2c0 aux3c1 aux4c1 aux5c1 l6c5r0
    · rcases aux3c with aux3c0 | aux3c1
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close78 aux1c1 aux2c1 aux3c0 aux4c0 aux5c0 l6c2r0
            · exact close79 aux1c1 aux3c0 aux4c0 aux5c0 l6c3r0
            · exact close80 aux1c1 aux3c0 aux5c0 l6c4r0
            · exact close81 aux1c1 aux3c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close82 aux1c1 aux2c1 aux3c0 aux4c0 aux5c1 l6c2r0
            · exact close83 aux1c1 aux3c0 aux4c0 aux5c1 l6c3r0
            · exact close84 aux1c1 aux3c0 aux4c0 aux5c1 l6c4r0
            · exact close85 aux1c1 aux3c0 aux4c0 aux5c1 l6c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close86 aux1c1 aux3c0 aux5c0 l6c2r0
            · exact close87 aux1c1 aux3c0 aux5c0 l6c3r0
            · exact close88 aux1c1 aux3c0 aux5c0 l6c4r0
            · exact close89 aux1c1 aux3c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close90 aux1c1 aux3c0 aux4c1 aux5c1 l6c2r0
            · exact close91 aux1c1 aux3c0 aux4c1 aux5c1 l6c3r0
            · exact close92 aux1c1 aux3c0 aux4c1 aux5c1 l6c4r0
            · exact close93 aux1c1 aux3c0 aux4c1 aux5c1 l6c5r0
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close94 aux1c1 aux2c1 aux3c1 aux4c0 aux5c0 l6c2r0
            · exact close95 aux1c1 aux2c1 aux3c1 aux4c0 aux5c0 l6c3r0
            · exact close96 aux1c1 aux2c1 aux3c1 aux4c0 aux5c0 l6c4r0
            · exact close97 aux1c1 aux2c1 aux3c1 aux4c0 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close98 aux1c1 aux2c1 aux3c1 aux4c0 aux5c1 l6c2r0
            · exact close99 aux1c1 aux2c1 aux3c1 aux4c0 aux5c1 l6c3r0
            · exact close100 aux1c1 aux2c1 aux3c1 aux4c0 aux5c1 l6c4r0
            · exact close101 aux1c1 aux2c1 aux3c1 aux4c0 aux5c1 l6c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close102 aux1c1 aux2c1 aux3c1 aux5c0 l6c2r0
            · exact close103 aux1c1 aux2c1 aux3c1 aux5c0 l6c3r0
            · exact close104 aux1c1 aux2c1 aux3c1 aux5c0 l6c4r0
            · exact close105 aux1c1 aux2c1 aux3c1 aux5c0 l6c5r0
          · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
            · exact close0 l6c0r0
            · exact close1 l6c1r0
            · exact close106 aux1c1 aux2c1 aux3c1 aux4c1 aux5c1 l6c2r0
            · exact close107 aux1c1 aux2c1 aux3c1 aux4c1 aux5c1 l6c3r0
            · exact close108 aux1c1 aux2c1 aux3c1 aux4c1 aux5c1 l6c4r0
            · exact close109 aux1c1 aux2c1 aux3c1 aux4c1 aux5c1 l6c5r0

theorem core_total_fourth («t» «l» «a» «h» «ph» «k» «r» «E» «d1» «dy» «dp» «fo» «d2» «n0» «n1» «n3» «exceptional» «wf» «z0» «z1» «z2» «z3» «z5» «z6» «z7» «z8» «z9» «z12» «z22» : ℚ)
    (h0 : («wf» ≥ (5242874 : ℚ)))
    (h1 : («n0» ≥ (0 : ℚ)))
    (h2 : («n1» ≥ (0 : ℚ)))
    (h3 : («exceptional» ≥ (0 : ℚ)))
    (h4 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h5 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h6 : (((0 : ℚ) + ((-(1 : ℚ)) * «z1») + ((1 : ℚ) * «z6»)) ≤ (0 : ℚ)))
    (h7 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)))
    (h8 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)))
    (h9 : (((0 : ℚ) + ((524288 : ℚ) * «z9») + ((1048576 : ℚ) * «z12») + ((-(524288 : ℚ)) * «z22»)) ≤ (-(2097137 : ℚ))))
    (h10 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)))
    (h11 : (((1048576 : ℚ) + «ph») = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z12»))))
    (h12 : ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ (max «k» «E»)))
    (h13 : («z5» ≥ (0 : ℚ)))
    (h14 : («n0» = ((2097152 : ℚ) * «z0»)))
    (h15 : («n1» = ((2097152 : ℚ) * «z1»)))
    (h16 : («n3» = ((2097152 : ℚ) * «z3»)))
    (h17 : («wf» = ((1048575 : ℚ) * «z22»)))
    (h18 : («wf» = («t» + (5242874 : ℚ))))
    (h19 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)))
    (h20 : («n3» > (0 : ℚ)))
    (h21 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)))
    (h22 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))))
    (h23 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h24 : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) + ((4 : ℚ) * «n3»)) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - «n0») ≤ ((((«k» / (2 : ℚ)) - («dp» + «d2»)) + ((((«dp» + «d2») - (((1048576 : ℚ) + «ph») - «E» - «k»)) + ((6 : ℚ) * «n0») + ((3 : ℚ) * «n1») + ((-1 : ℚ) * «exceptional») + ((-6 : ℚ) * «n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((«dp» + «d2») - (((1048576 : ℚ) + «ph») - «E» - «k»)) + ((6 : ℚ) * «n0») + ((3 : ℚ) * «n1») + ((-1 : ℚ) * «exceptional») + ((-6 : ℚ) * «n3»)) / (2 : ℚ))) + ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * «l»))))
    (h25 : («a» ≤ «t»))
    (h26 : («d2» ≤ «fo»))
    (h27 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))))
    (h28 : («l» = («n0» + «n1»)))
    (h29 : («ph» = («d1» + ((2 : ℚ) * «dy»))))
    (h30 : (((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * «n3») - ((2 : ℚ) * «n1») - ((3 : ℚ) * «n0»))))
    (h31 : ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)))
    : False := by
  let aux0 : ℚ := (max «k» «E»)
  have aux0c : aux0 = «k» ∨ aux0 = «E» := max_choice _ _
  change («wf» ≥ (5242874 : ℚ)) at h0
  have l0r0 : («wf» ≥ (5242874 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≥ (0 : ℚ)) at h1
  have l1r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («n1» ≥ (0 : ℚ)) at h2
  have l2r0 : («n1» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change («exceptional» ≥ (0 : ℚ)) at h3
  have l3r0 : («exceptional» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h4
  have l4r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h5
  have l5 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z1») + ((1 : ℚ) * «z6»)) ≤ (0 : ℚ)) at h6
  have l6r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z1») + ((1 : ℚ) * «z6»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) at h7
  have l7r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) at h8
  have l8r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change (((0 : ℚ) + ((524288 : ℚ) * «z9») + ((1048576 : ℚ) * «z12») + ((-(524288 : ℚ)) * «z22»)) ≤ (-(2097137 : ℚ))) at h9
  have l9r0 : (((0 : ℚ) + ((524288 : ℚ) * «z9») + ((1048576 : ℚ) * «z12») + ((-(524288 : ℚ)) * «z22»)) ≤ (-(2097137 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) at h10
  have l10r0 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change (((1048576 : ℚ) + «ph») = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z12»))) at h11
  have l11r0 : (((1048576 : ℚ) + «ph») = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z12»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ aux0) at h12
  have l12r0 : ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change («z5» ≥ (0 : ℚ)) at h13
  have l13r0 : («z5» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change («n0» = ((2097152 : ℚ) * «z0»)) at h14
  have l14r0 : («n0» = ((2097152 : ℚ) * «z0»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change («n1» = ((2097152 : ℚ) * «z1»)) at h15
  have l15r0 : («n1» = ((2097152 : ℚ) * «z1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change («n3» = ((2097152 : ℚ) * «z3»)) at h16
  have l16r0 : («n3» = ((2097152 : ℚ) * «z3»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change («wf» = ((1048575 : ℚ) * «z22»)) at h17
  have l17r0 : («wf» = ((1048575 : ℚ) * «z22»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change («wf» = («t» + (5242874 : ℚ))) at h18
  have l18r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) at h19
  have l19r0 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change («n3» > (0 : ℚ)) at h20
  have l20r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) at h21
  have l21r0 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) at h22
  have l22r0 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change ((«h» + (2 : ℚ)) ≤ «t») at h23
  have l23r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  change ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) + ((4 : ℚ) * «n3»)) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - «n0») ≤ ((((«k» / (2 : ℚ)) - («dp» + «d2»)) + ((((«dp» + «d2») - (((1048576 : ℚ) + «ph») - «E» - «k»)) + ((6 : ℚ) * «n0») + ((3 : ℚ) * «n1») + ((-1 : ℚ) * «exceptional») + ((-6 : ℚ) * «n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((«dp» + «d2») - (((1048576 : ℚ) + «ph») - «E» - «k»)) + ((6 : ℚ) * «n0») + ((3 : ℚ) * «n1») + ((-1 : ℚ) * «exceptional») + ((-6 : ℚ) * «n3»)) / (2 : ℚ))) + ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * «l»))) at h24
  have l24r0 : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) + ((4 : ℚ) * «n3»)) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - «n0») ≤ ((((«k» / (2 : ℚ)) - («dp» + «d2»)) + ((((«dp» + «d2») - (((1048576 : ℚ) + «ph») - «E» - «k»)) + ((6 : ℚ) * «n0») + ((3 : ℚ) * «n1») + ((-1 : ℚ) * «exceptional») + ((-6 : ℚ) * «n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((«dp» + «d2») - (((1048576 : ℚ) + «ph») - «E» - «k»)) + ((6 : ℚ) * «n0») + ((3 : ℚ) * «n1») + ((-1 : ℚ) * «exceptional») + ((-6 : ℚ) * «n3»)) / (2 : ℚ))) + ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * «l»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h24
  change («a» ≤ «t») at h25
  have l25r0 : («a» ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h25
  change («d2» ≤ «fo») at h26
  have l26r0 : («d2» ≤ «fo») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h26
  change («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) at h27
  have l27r0 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h27
  change («l» = («n0» + «n1»)) at h28
  have l28r0 : («l» = («n0» + «n1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h28
  change («ph» = («d1» + ((2 : ℚ) * «dy»))) at h29
  have l29r0 : («ph» = («d1» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h29
  change (((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * «n3») - ((2 : ℚ) * «n1») - ((3 : ℚ) * «n0»))) at h30
  have l30r0 : (((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * «n3») - ((2 : ℚ) * «n1») - ((3 : ℚ) * «n0»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h30
  change ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)) at h31
  have l31r0 : ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h31
  have close0 (l5c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l19r0, l1r0, l20r0, l4r0, l5c0r0, l6r0, l7r0, l8r0]
  have close1 (l5c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l19r0, l1r0, l20r0, l4r0, l5c1r0, l6r0, l7r0, l8r0]
  have close2 (aux0c0 : (aux0 = «k»)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0c0, l12r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l31r0, l3r0, l5c2r0]
  have close3 (aux0c0 : (aux0 = «k»)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0c0, l12r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l31r0, l3r0, l5c3r0]
  have close4 (aux0c0 : (aux0 = «k»)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0c0, l12r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l31r0, l3r0, l5c4r0]
  have close5 (aux0c0 : (aux0 = «k»)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0c0, l12r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l31r0, l3r0, l5c5r0]
  have close6 (aux0c1 : (aux0 = «E»)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0c1, l11r0, l12r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l3r0, l5c2r0, l9r0]
  have close7 (aux0c1 : (aux0 = «E»)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0c1, l11r0, l12r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l3r0, l5c3r0, l9r0]
  have close8 (aux0c1 : (aux0 = «E»)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0c1, l11r0, l12r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l3r0, l5c4r0, l9r0]
  have close9 (aux0c1 : (aux0 = «E»)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0c1, l11r0, l12r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l3r0, l5c5r0, l9r0]
  rcases aux0c with aux0c0 | aux0c1
  · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
    · exact close0 l5c0r0
    · exact close1 l5c1r0
    · exact close2 aux0c0 l5c2r0
    · exact close3 aux0c0 l5c3r0
    · exact close4 aux0c0 l5c4r0
    · exact close5 aux0c0 l5c5r0
  · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
    · exact close0 l5c0r0
    · exact close1 l5c1r0
    · exact close6 aux0c1 l5c2r0
    · exact close7 aux0c1 l5c3r0
    · exact close8 aux0c1 l5c4r0
    · exact close9 aux0c1 l5c5r0

theorem core_total_loss («t» «a» «h» «ph» «eps» «k» «r» «E» «d1» «dy» «dp» «fo» «d2» «n0» «n1» «n3» «exceptional» «wf» «z0» «z1» «z2» «z3» «z4» «z5» «z6» «z7» «z8» «z9» «z10» «z15» «z16» «z17» «z22» : ℚ)
    (h0 : («wf» ≥ (5242874 : ℚ)))
    (h1 : («n0» ≥ (0 : ℚ)))
    (h2 : («n1» ≥ (0 : ℚ)))
    (h3 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h4 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h5 : (((0 : ℚ) + ((-(1 : ℚ)) * «z0») + ((-(1 : ℚ)) * «z1») + ((-(1 : ℚ)) * «z2») + ((-(1 : ℚ)) * «z3»)) ≤ (-(1 : ℚ))))
    (h6 : (((0 : ℚ) + ((-(1 : ℚ)) * «z1») + ((1 : ℚ) * «z15»)) ≤ (0 : ℚ)))
    (h7 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z16»)) ≤ (0 : ℚ)))
    (h8 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)))
    (h9 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z17»)) ≤ (0 : ℚ)))
    (h10 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)))
    (h11 : (((0 : ℚ) + ((1048576 : ℚ) * «z1») + ((4194304 : ℚ) * «z2») + ((8388608 : ℚ) * «z3») + ((4194304 : ℚ) * «z4») + ((1048576 : ℚ) * «z9») + ((-(1048576 : ℚ)) * «z15») + ((-(2097152 : ℚ)) * «z16») + ((-(2097152 : ℚ)) * «z17») + ((-(1048576 : ℚ)) * «z22»)) ≤ (-(3145713 : ℚ))))
    (h12 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)))
    (h13 : («eps» = (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))))
    (h14 : (((«E» - ((1048576 : ℚ) + «ph»)) + (4194304 : ℚ) + (((3 : ℚ) / (2 : ℚ)) * ((2097152 : ℚ) * «z9»))) ≥ ((2097152 : ℚ) * («z2» + «z16» + ((3 : ℚ) * «z3») + «z17»))))
    (h15 : («z4» ≥ (0 : ℚ)))
    (h16 : («z5» ≥ (0 : ℚ)))
    (h17 : («n0» = ((2097152 : ℚ) * «z0»)))
    (h18 : («n1» = ((2097152 : ℚ) * «z1»)))
    (h19 : («n3» = ((2097152 : ℚ) * «z3»)))
    (h20 : («wf» = ((1048575 : ℚ) * «z22»)))
    (h21 : («wf» = («t» + (5242874 : ℚ))))
    (h22 : (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)))
    (h23 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)))
    (h24 : («n3» > (0 : ℚ)))
    (h25 : (((56 : ℚ) * (((1048576 : ℚ) + «ph») - «E» - «k»)) ≤ (((48 : ℚ) * («dp» + «d2»)) + ((7 : ℚ) * («d1» - ((2 : ℚ) * «d2»))) + ((8 : ℚ) * «exceptional») + ((-336 : ℚ) * «n3») + ((224 : ℚ) * «n1») + ((336 : ℚ) * «n0»))))
    (h26 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)))
    (h27 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)))
    (h28 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))))
    (h29 : ((«dp» + «r») ≤ («dy» + (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ)))))))
    (h30 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h31 : («a» ≤ «t»))
    (h32 : («d2» ≤ «fo»))
    (h33 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))))
    (h34 : («ph» = («d1» + ((2 : ℚ) * «dy»))))
    : False := by
  let aux0 : ℚ := (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))
  have aux0a : ((0 : ℚ) ≤ aux0) := le_max_left _ _
  let aux1 : ℚ := (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
  have aux1c : aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)) ∨ aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) := max_choice _ _
  change («wf» ≥ (5242874 : ℚ)) at h0
  have l0r0 : («wf» ≥ (5242874 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≥ (0 : ℚ)) at h1
  have l1r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («n1» ≥ (0 : ℚ)) at h2
  have l2r0 : («n1» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h3
  have l3r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h4
  have l4 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z0») + ((-(1 : ℚ)) * «z1») + ((-(1 : ℚ)) * «z2») + ((-(1 : ℚ)) * «z3»)) ≤ (-(1 : ℚ))) at h5
  have l5r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z0») + ((-(1 : ℚ)) * «z1») + ((-(1 : ℚ)) * «z2») + ((-(1 : ℚ)) * «z3»)) ≤ (-(1 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z1») + ((1 : ℚ) * «z15»)) ≤ (0 : ℚ)) at h6
  have l6r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z1») + ((1 : ℚ) * «z15»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z16»)) ≤ (0 : ℚ)) at h7
  have l7r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z16»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) at h8
  have l8r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z17»)) ≤ (0 : ℚ)) at h9
  have l9r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z17»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) at h10
  have l10r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change (((0 : ℚ) + ((1048576 : ℚ) * «z1») + ((4194304 : ℚ) * «z2») + ((8388608 : ℚ) * «z3») + ((4194304 : ℚ) * «z4») + ((1048576 : ℚ) * «z9») + ((-(1048576 : ℚ)) * «z15») + ((-(2097152 : ℚ)) * «z16») + ((-(2097152 : ℚ)) * «z17») + ((-(1048576 : ℚ)) * «z22»)) ≤ (-(3145713 : ℚ))) at h11
  have l11r0 : (((0 : ℚ) + ((1048576 : ℚ) * «z1») + ((4194304 : ℚ) * «z2») + ((8388608 : ℚ) * «z3») + ((4194304 : ℚ) * «z4») + ((1048576 : ℚ) * «z9») + ((-(1048576 : ℚ)) * «z15») + ((-(2097152 : ℚ)) * «z16») + ((-(2097152 : ℚ)) * «z17») + ((-(1048576 : ℚ)) * «z22»)) ≤ (-(3145713 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) at h12
  have l12r0 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change («eps» = aux0) at h13
  have l13r0 : («eps» = aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change (((«E» - ((1048576 : ℚ) + «ph»)) + (4194304 : ℚ) + (((3 : ℚ) / (2 : ℚ)) * ((2097152 : ℚ) * «z9»))) ≥ ((2097152 : ℚ) * («z2» + «z16» + ((3 : ℚ) * «z3») + «z17»))) at h14
  have l14r0 : (((«E» - ((1048576 : ℚ) + «ph»)) + (4194304 : ℚ) + (((3 : ℚ) / (2 : ℚ)) * ((2097152 : ℚ) * «z9»))) ≥ ((2097152 : ℚ) * («z2» + «z16» + ((3 : ℚ) * «z3») + «z17»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change («z4» ≥ (0 : ℚ)) at h15
  have l15r0 : («z4» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change («z5» ≥ (0 : ℚ)) at h16
  have l16r0 : («z5» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change («n0» = ((2097152 : ℚ) * «z0»)) at h17
  have l17r0 : («n0» = ((2097152 : ℚ) * «z0»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change («n1» = ((2097152 : ℚ) * «z1»)) at h18
  have l18r0 : («n1» = ((2097152 : ℚ) * «z1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change («n3» = ((2097152 : ℚ) * «z3»)) at h19
  have l19r0 : («n3» = ((2097152 : ℚ) * «z3»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change («wf» = ((1048575 : ℚ) * «z22»)) at h20
  have l20r0 : («wf» = ((1048575 : ℚ) * «z22»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change («wf» = («t» + (5242874 : ℚ))) at h21
  have l21r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)) at h22
  have l22r0 : (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) at h23
  have l23r0 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  change («n3» > (0 : ℚ)) at h24
  have l24r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h24
  change (((56 : ℚ) * (((1048576 : ℚ) + «ph») - «E» - «k»)) ≤ (((48 : ℚ) * («dp» + «d2»)) + ((7 : ℚ) * («d1» - ((2 : ℚ) * «d2»))) + ((8 : ℚ) * «exceptional») + ((-336 : ℚ) * «n3») + ((224 : ℚ) * «n1») + ((336 : ℚ) * «n0»))) at h25
  have l25r0 : (((56 : ℚ) * (((1048576 : ℚ) + «ph») - «E» - «k»)) ≤ (((48 : ℚ) * («dp» + «d2»)) + ((7 : ℚ) * («d1» - ((2 : ℚ) * «d2»))) + ((8 : ℚ) * «exceptional») + ((-336 : ℚ) * «n3») + ((224 : ℚ) * «n1») + ((336 : ℚ) * «n0»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h25
  change ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) at h26
  have l26r0 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h26
  change ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) at h27
  have l27r0 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h27
  change ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) at h28
  have l28r0 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h28
  change ((«dp» + «r») ≤ («dy» + aux1)) at h29
  have l29r0 : ((«dp» + «r») ≤ («dy» + aux1)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h29
  change ((«h» + (2 : ℚ)) ≤ «t») at h30
  have l30r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h30
  change («a» ≤ «t») at h31
  have l31r0 : («a» ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h31
  change («d2» ≤ «fo») at h32
  have l32r0 : («d2» ≤ «fo») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h32
  change («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) at h33
  have l33r0 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h33
  change («ph» = («d1» + ((2 : ℚ) * «dy»))) at h34
  have l34r0 : («ph» = («d1» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h34
  have close0 (l4c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l12r0, l16r0, l17r0, l18r0, l19r0, l22r0, l23r0, l24r0, l3r0, l4c0r0, l8r0]
  have close1 (l4c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l12r0, l16r0, l17r0, l18r0, l19r0, l22r0, l23r0, l24r0, l3r0, l4c1r0, l8r0]
  have close2 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l4c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, l11r0, l14r0, l15r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l32r0, l33r0, l34r0, l3r0, l4c2r0, l5r0, l6r0, l7r0, l9r0]
  have close3 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l4c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, l11r0, l14r0, l15r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l32r0, l33r0, l34r0, l3r0, l4c3r0, l5r0, l6r0, l7r0, l9r0]
  have close4 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l4c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, l11r0, l14r0, l15r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l32r0, l33r0, l34r0, l3r0, l4c4r0, l5r0, l6r0, l7r0, l9r0]
  have close5 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l4c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, l11r0, l14r0, l15r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l32r0, l33r0, l34r0, l3r0, l4c5r0, l5r0, l6r0, l7r0, l9r0]
  have close6 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l4c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, l11r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l24r0, l25r0, l26r0, l28r0, l29r0, l2r0, l30r0, l31r0, l32r0, l33r0, l34r0, l3r0, l4c2r0, l5r0, l6r0, l7r0, l9r0]
  have close7 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l4c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, l11r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l24r0, l25r0, l26r0, l28r0, l29r0, l2r0, l30r0, l31r0, l32r0, l33r0, l34r0, l3r0, l4c3r0, l5r0, l6r0, l7r0, l9r0]
  have close8 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l4c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, l11r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l24r0, l25r0, l26r0, l28r0, l29r0, l2r0, l30r0, l31r0, l32r0, l33r0, l34r0, l3r0, l4c4r0, l5r0, l6r0, l7r0, l9r0]
  have close9 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l4c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, l11r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l24r0, l25r0, l26r0, l28r0, l29r0, l2r0, l30r0, l31r0, l32r0, l33r0, l34r0, l3r0, l4c5r0, l5r0, l6r0, l7r0, l9r0]
  rcases aux1c with aux1c0 | aux1c1
  · rcases l4 with l4c0r0 | l4c1r0 | l4c2r0 | l4c3r0 | l4c4r0 | l4c5r0
    · exact close0 l4c0r0
    · exact close1 l4c1r0
    · exact close2 aux1c0 l4c2r0
    · exact close3 aux1c0 l4c3r0
    · exact close4 aux1c0 l4c4r0
    · exact close5 aux1c0 l4c5r0
  · rcases l4 with l4c0r0 | l4c1r0 | l4c2r0 | l4c3r0 | l4c4r0 | l4c5r0
    · exact close0 l4c0r0
    · exact close1 l4c1r0
    · exact close6 aux1c1 l4c2r0
    · exact close7 aux1c1 l4c3r0
    · exact close8 aux1c1 l4c4r0
    · exact close9 aux1c1 l4c5r0

theorem core_total_phi1 («t» «l» «a» «h» «ph» «eps» «k» «r» «E» «d1» «dp» «n0» «n1» «n3» «exceptional» «wf» «z9» «z10» «z12» «z14» «z22» : ℚ)
    (h0 : («wf» ≤ (5538540 : ℚ)))
    (h1 : («n0» ≥ (0 : ℚ)))
    (h2 : («n0» ≤ (3499 : ℚ)))
    (h3 : («n1» ≥ (0 : ℚ)))
    (h4 : («exceptional» ≥ (0 : ℚ)))
    (h5 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h6 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h7 : (((0 : ℚ) + ((1048576 : ℚ) * «z10») + ((2097152 : ℚ) * «z12») + ((-(1048576 : ℚ)) * «z22»)) ≤ (-(3670001 : ℚ))))
    (h8 : (((0 : ℚ) + ((524288 : ℚ) * «z9») + ((1048576 : ℚ) * «z14») + ((-(524288 : ℚ)) * «z22»)) ≤ (-(1048561 : ℚ))))
    (h9 : («eps» = (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))))
    (h10 : (((1048576 : ℚ) + «ph») = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z12»))))
    (h11 : (((«E» - ((1048576 : ℚ) + «ph»)) + (4194304 : ℚ)) ≤ (max ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z14»)) (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))))
    (h12 : ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ (max «k» «E»)))
    (h13 : («wf» = ((1048575 : ℚ) * «z22»)))
    (h14 : («wf» = («t» + (5242874 : ℚ))))
    (h15 : («n1» ≤ («t» + (6999 : ℚ))))
    (h16 : («n3» > (0 : ℚ)))
    (h17 : (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + «dp» + («d1» / (2 : ℚ)) + (((8 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-2 : ℚ) * «exceptional») + ((-12 : ℚ) * «n3»)))))
    (h18 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)))
    (h19 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h20 : ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)))
    (h21 : (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r»))
    (h22 : («a» ≤ «t»))
    (h23 : («l» = («n0» + «n1»)))
    : False := by
  let aux0 : ℚ := (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))
  have aux0a : ((0 : ℚ) ≤ aux0) := le_max_left _ _
  have aux0b : ((((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)) ≤ aux0) := le_max_right _ _
  let aux1 : ℚ := (max ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z14»)) (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))
  have aux1c : aux1 = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z14»)) ∨ aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))) := max_choice _ _
  let aux2 : ℚ := (max «k» «E»)
  have aux2b : («E» ≤ aux2) := le_max_right _ _
  have aux2c : aux2 = «k» ∨ aux2 = «E» := max_choice _ _
  change («wf» ≤ (5538540 : ℚ)) at h0
  have l0r0 : («wf» ≤ (5538540 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≥ (0 : ℚ)) at h1
  have l1r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («n0» ≤ (3499 : ℚ)) at h2
  have l2r0 : («n0» ≤ (3499 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change («n1» ≥ (0 : ℚ)) at h3
  have l3r0 : («n1» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change («exceptional» ≥ (0 : ℚ)) at h4
  have l4r0 : («exceptional» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h5
  have l5r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h6
  have l6 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change (((0 : ℚ) + ((1048576 : ℚ) * «z10») + ((2097152 : ℚ) * «z12») + ((-(1048576 : ℚ)) * «z22»)) ≤ (-(3670001 : ℚ))) at h7
  have l7r0 : (((0 : ℚ) + ((1048576 : ℚ) * «z10») + ((2097152 : ℚ) * «z12») + ((-(1048576 : ℚ)) * «z22»)) ≤ (-(3670001 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change (((0 : ℚ) + ((524288 : ℚ) * «z9») + ((1048576 : ℚ) * «z14») + ((-(524288 : ℚ)) * «z22»)) ≤ (-(1048561 : ℚ))) at h8
  have l8r0 : (((0 : ℚ) + ((524288 : ℚ) * «z9») + ((1048576 : ℚ) * «z14») + ((-(524288 : ℚ)) * «z22»)) ≤ (-(1048561 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change («eps» = aux0) at h9
  have l9r0 : («eps» = aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change (((1048576 : ℚ) + «ph») = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z12»))) at h10
  have l10r0 : (((1048576 : ℚ) + «ph») = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z12»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change (((«E» - ((1048576 : ℚ) + «ph»)) + (4194304 : ℚ)) ≤ aux1) at h11
  have l11r0 : (((«E» - ((1048576 : ℚ) + «ph»)) + (4194304 : ℚ)) ≤ aux1) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ aux2) at h12
  have l12r0 : ((((2 : ℚ) * «a») + ((4 : ℚ) * «r»)) ≤ aux2) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change («wf» = ((1048575 : ℚ) * «z22»)) at h13
  have l13r0 : («wf» = ((1048575 : ℚ) * «z22»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change («wf» = («t» + (5242874 : ℚ))) at h14
  have l14r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change («n1» ≤ («t» + (6999 : ℚ))) at h15
  have l15r0 : («n1» ≤ («t» + (6999 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change («n3» > (0 : ℚ)) at h16
  have l16r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + «dp» + («d1» / (2 : ℚ)) + (((8 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-2 : ℚ) * «exceptional») + ((-12 : ℚ) * «n3»)))) at h17
  have l17r0 : (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + «dp» + («d1» / (2 : ℚ)) + (((8 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-2 : ℚ) * «exceptional») + ((-12 : ℚ) * «n3»)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) at h18
  have l18r0 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change ((«h» + (2 : ℚ)) ≤ «t») at h19
  have l19r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)) at h20
  have l20r0 : ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r») at h21
  have l21r0 : (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change («a» ≤ «t») at h22
  have l22r0 : («a» ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change («l» = («n0» + «n1»)) at h23
  have l23r0 : («l» = («n0» + «n1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  have close0 (l6c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l14r0, l15r0, l16r0, l2r0, l5r0, l6c0r0]
  have close1 (l6c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l14r0, l15r0, l16r0, l2r0, l5r0, l6c1r0]
  have close2 (aux1c0 : (aux1 = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z14»)))) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, l11r0, l13r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l22r0, l3r0, l4r0, l6c2r0, l8r0, l9r0]
  have close3 (aux1c0 : (aux1 = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z14»)))) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, l11r0, l13r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l22r0, l3r0, l4r0, l6c3r0, l8r0, l9r0]
  have close4 (aux1c0 : (aux1 = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z14»)))) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, l0r0, l11r0, l13r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l22r0, l4r0, l6c4r0, l8r0, l9r0]
  have close5 (aux1c0 : (aux1 = ((2097152 : ℚ) * ((«z9» / (2 : ℚ)) + «z14»)))) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, l11r0, l13r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l22r0, l3r0, l4r0, l6c5r0, l8r0, l9r0]
  have close6 (aux1c1 : (aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))) (aux2c0 : (aux2 = «k»)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux0b, aux1c1, aux2b, aux2c0, l0r0, l11r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l22r0, l4r0, l6c2r0, l9r0]
  have close7 (aux1c1 : (aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))) (aux2c0 : (aux2 = «k»)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux0b, aux1c1, aux2b, aux2c0, l0r0, l11r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l22r0, l4r0, l6c3r0, l9r0]
  have close8 (aux1c1 : (aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))) (aux2c0 : (aux2 = «k»)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux0b, aux1c1, aux2b, aux2c0, l0r0, l11r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l22r0, l4r0, l6c4r0, l9r0]
  have close9 (aux1c1 : (aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))) (aux2c0 : (aux2 = «k»)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux0b, aux1c1, aux2b, aux2c0, l0r0, l11r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l22r0, l4r0, l6c5r0, l9r0]
  have close10 (aux1c1 : (aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))) (aux2c1 : (aux2 = «E»)) (l6c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0b, aux1c1, aux2c1, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l3r0, l4r0, l6c2r0, l7r0, l9r0]
  have close11 (aux1c1 : (aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))) (aux2c1 : (aux2 = «E»)) (l6c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0b, aux1c1, aux2c1, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l3r0, l4r0, l6c3r0, l7r0, l9r0]
  have close12 (aux1c1 : (aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))) (aux2c1 : (aux2 = «E»)) (l6c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0b, aux1c1, aux2c1, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l3r0, l4r0, l6c4r0, l7r0, l9r0]
  have close13 (aux1c1 : (aux1 = (((1048576 : ℚ) + «ph») + ((2 : ℚ) * ((2097152 : ℚ) * («z10» - «z9»)))))) (aux2c1 : (aux2 = «E»)) (l6c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0b, aux1c1, aux2c1, l10r0, l11r0, l12r0, l13r0, l14r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l3r0, l4r0, l6c5r0, l7r0, l9r0]
  rcases aux1c with aux1c0 | aux1c1
  · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
    · exact close0 l6c0r0
    · exact close1 l6c1r0
    · exact close2 aux1c0 l6c2r0
    · exact close3 aux1c0 l6c3r0
    · exact close4 aux1c0 l6c4r0
    · exact close5 aux1c0 l6c5r0
  · rcases aux2c with aux2c0 | aux2c1
    · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
      · exact close0 l6c0r0
      · exact close1 l6c1r0
      · exact close6 aux1c1 aux2c0 l6c2r0
      · exact close7 aux1c1 aux2c0 l6c3r0
      · exact close8 aux1c1 aux2c0 l6c4r0
      · exact close9 aux1c1 aux2c0 l6c5r0
    · rcases l6 with l6c0r0 | l6c1r0 | l6c2r0 | l6c3r0 | l6c4r0 | l6c5r0
      · exact close0 l6c0r0
      · exact close1 l6c1r0
      · exact close10 aux1c1 aux2c1 l6c2r0
      · exact close11 aux1c1 aux2c1 l6c3r0
      · exact close12 aux1c1 aux2c1 l6c4r0
      · exact close13 aux1c1 aux2c1 l6c5r0

theorem core_total_phi2 («t» «l» «a» «h» «ph» «eps» «k» «r» «E» «xi» «d1» «dy» «dp» «B» «n0» «n1» «n3» «exceptional» «wf» «z9» «z10» : ℚ)
    (h0 : («n0» ≥ (0 : ℚ)))
    (h1 : («n0» ≤ (3499 : ℚ)))
    (h2 : («exceptional» ≥ (0 : ℚ)))
    (h3 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h4 : («wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * «n3»))))
    (h5 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h6 : («eps» = (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))))
    (h7 : («wf» = («t» + (5242874 : ℚ))))
    (h8 : («n1» ≤ («t» + (6999 : ℚ))))
    (h9 : («n3» > (0 : ℚ)))
    (h10 : (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + «dp» + («d1» / (2 : ℚ)) + (((10 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-2 : ℚ) * «exceptional») + ((-12 : ℚ) * «n3»)))))
    (h11 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)))
    (h12 : ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)))
    (h13 : ((«dp» + «r») ≤ («dy» + (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ)))))))
    (h14 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h15 : ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)))
    (h16 : (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r»))
    (h17 : («E» ≤ (max (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) (((2 : ℚ) * «r») + «ph» + (max ((«a» + «h») / (2 : ℚ)) («ph» + (1 : ℚ)))))))
    (h18 : («a» ≤ «t»))
    (h19 : («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))))
    (h20 : («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))))
    (h21 : («l» = («n0» + «n1»)))
    (h22 : («ph» = («d1» + ((2 : ℚ) * «dy»))))
    (h23 : («xi» = (max (0 : ℚ) (max ((«a» + ((4 : ℚ) * «eps»)) - «t») ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»)))))
    (h24 : («d1» ≥ (-«l»)))
    (h25 : («dp» ≥ (0 : ℚ)))
    : False := by
  let aux0 : ℚ := (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))
  have aux0a : ((0 : ℚ) ≤ aux0) := le_max_left _ _
  let aux1 : ℚ := (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
  have aux1a : (((«t» / (2 : ℚ)) - (2 : ℚ)) ≤ aux1) := le_max_left _ _
  have aux1b : (((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) ≤ aux1) := le_max_right _ _
  have aux1c : aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)) ∨ aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) := max_choice _ _
  let aux2 : ℚ := (max ((«a» + «h») / (2 : ℚ)) («ph» + (1 : ℚ)))
  have aux2a : (((«a» + «h») / (2 : ℚ)) ≤ aux2) := le_max_left _ _
  have aux2b : ((«ph» + (1 : ℚ)) ≤ aux2) := le_max_right _ _
  have aux2c : aux2 = ((«a» + «h») / (2 : ℚ)) ∨ aux2 = («ph» + (1 : ℚ)) := max_choice _ _
  let aux3 : ℚ := (max (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) (((2 : ℚ) * «r») + «ph» + aux2))
  have aux3c : aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)) ∨ aux3 = (((2 : ℚ) * «r») + «ph» + aux2) := max_choice _ _
  let aux4 : ℚ := (max ((«a» + ((4 : ℚ) * «eps»)) - «t») ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))
  have aux4a : (((«a» + ((4 : ℚ) * «eps»)) - «t») ≤ aux4) := le_max_left _ _
  have aux4b : (((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t») ≤ aux4) := le_max_right _ _
  have aux4c : aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t») ∨ aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t») := max_choice _ _
  let aux5 : ℚ := (max (0 : ℚ) aux4)
  have aux5a : ((0 : ℚ) ≤ aux5) := le_max_left _ _
  have aux5b : (aux4 ≤ aux5) := le_max_right _ _
  have aux5c : aux5 = (0 : ℚ) ∨ aux5 = aux4 := max_choice _ _
  change («n0» ≥ (0 : ℚ)) at h0
  have l0r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≤ (3499 : ℚ)) at h1
  have l1r0 : («n0» ≤ (3499 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («exceptional» ≥ (0 : ℚ)) at h2
  have l2r0 : («exceptional» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h3
  have l3r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change («wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * «n3»))) at h4
  have l4r0 : («wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * «n3»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h5
  have l5 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change («eps» = aux0) at h6
  have l6r0 : («eps» = aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change («wf» = («t» + (5242874 : ℚ))) at h7
  have l7r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change («n1» ≤ («t» + (6999 : ℚ))) at h8
  have l8r0 : («n1» ≤ («t» + (6999 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change («n3» > (0 : ℚ)) at h9
  have l9r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + «dp» + («d1» / (2 : ℚ)) + (((10 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-2 : ℚ) * «exceptional») + ((-12 : ℚ) * «n3»)))) at h10
  have l10r0 : (((2 : ℚ) * (((1048576 : ℚ) + «ph») - «E»)) ≤ (((2 : ℚ) * «k») + «dp» + («d1» / (2 : ℚ)) + (((10 : ℚ) * «n0») + ((8 : ℚ) * «n1») + ((-2 : ℚ) * «exceptional») + ((-12 : ℚ) * «n3»)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) at h11
  have l11r0 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)) at h12
  have l12r0 : ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change ((«dp» + «r») ≤ («dy» + aux1)) at h13
  have l13r0 : ((«dp» + «r») ≤ («dy» + aux1)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change ((«h» + (2 : ℚ)) ≤ «t») at h14
  have l14r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)) at h15
  have l15r0 : ((«k» + «eps» + (5 : ℚ)) ≤ ((2 : ℚ) * «t»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r») at h16
  have l16r0 : (((524288 : ℚ) - «k» - («a» / (2 : ℚ)) - ((3 : ℚ) * «l»)) ≤ «r») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change («E» ≤ aux3) at h17
  have l17r0 : («E» ≤ aux3) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change («a» ≤ «t») at h18
  have l18r0 : («a» ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))) at h19
  have l19r0 : («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))) at h20
  have l20r0 : («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change («l» = («n0» + «n1»)) at h21
  have l21r0 : («l» = («n0» + «n1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change («ph» = («d1» + ((2 : ℚ) * «dy»))) at h22
  have l22r0 : («ph» = («d1» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change («xi» = aux5) at h23
  have l23r0 : («xi» = aux5) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  change («d1» ≥ (-«l»)) at h24
  have l24r0 : («d1» ≥ (-«l»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h24
  change («dp» ≥ (0 : ℚ)) at h25
  have l25r0 : («dp» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h25
  have close0 (l5c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l1r0, l3r0, l4r0, l5c0r0, l7r0, l8r0, l9r0]
  have close1 (l5c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l1r0, l3r0, l4r0, l5c1r0, l7r0, l8r0, l9r0]
  have close2 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c0, aux4a, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close3 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c0, aux4a, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close4 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c0, aux4a, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close5 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c0, aux4a, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close6 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l7r0, l9r0]
  have close7 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close8 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close9 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  have close10 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c1, aux4a, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close11 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c1, aux4a, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close12 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c1, aux4a, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close13 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux3c1, aux4a, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close14 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2c0, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l17r0, l18r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l7r0, l9r0]
  have close15 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c0, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close16 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2c0, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l17r0, l18r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close17 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux2c0, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l17r0, l18r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  have close18 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux2b, aux2c0, aux4a, aux4c1, l6r0]
  have close19 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close20 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close21 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close22 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close23 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1b, aux1c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l7r0, l9r0]
  have close24 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux3c0, aux4c0, aux5a, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close25 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux3c0, aux4c0, aux5a, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close26 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux3c0, aux4c0, aux5a, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  have close27 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux3c0, aux4c1, aux5a, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l7r0, l9r0]
  have close28 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux3c0, aux4c1, aux5a, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close29 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close30 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close31 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close32 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close33 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close34 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close35 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close36 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close37 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close38 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close39 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2c1, aux3c1, aux4c1, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close40 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c1, aux3c1, aux4c1, aux5a, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close41 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c1, aux3c1, aux4c1, aux5a, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close42 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c1, aux3c1, aux4c1, aux5a, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  have close43 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close44 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close45 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux3c0, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close46 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux3c0, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close47 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l7r0, l9r0]
  have close48 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close49 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close50 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux2c0, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l17r0, l18r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  have close51 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close52 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close53 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, aux3c0, aux4a, aux4c1, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close54 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux2c0, aux3c0, aux4c1, aux5a, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close55 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux2c0, aux3c0, aux4c1, aux5a, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close56 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2b, aux2c0, aux3c0, aux4c1, aux5a, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  have close57 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close58 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close59 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close60 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close61 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c2r0, l7r0, l9r0]
  have close62 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close63 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close64 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l18r0, l19r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  have close65 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4a, aux4c1, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close66 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4a, aux4c1, aux5a, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close67 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c0, aux3c1, aux4a, aux4c1, aux5a, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close68 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + «h») / (2 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c0, aux3c1, aux4a, aux4c1, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close69 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux3c0, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close70 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close71 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close72 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2a, aux2c1, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close73 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2a, aux2c1, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close74 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2a, aux2c1, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close75 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2a, aux2c1, aux3c0, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close76 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close77 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux3c0, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close78 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux3c0, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close79 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux3c0, aux4c1, aux5a, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l7r0, l9r0]
  have close80 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close81 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux3c0, aux4c1, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close82 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (((2 : ℚ) * «ph») + ((2 : ℚ) * «B»)))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux3c0, aux4c1, aux5a, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l16r0, l17r0, l20r0, l21r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  have close83 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close84 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2a, aux2c1, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l7r0, l9r0]
  have close85 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1a, aux1c1, aux2a, aux2c1, aux3c1, aux4b, aux4c0, aux5b, aux5c0, l0r0, l10r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l7r0, l9r0]
  have close86 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4a, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close87 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close88 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close89 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close90 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c0 : (aux4 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c0, aux5c1, l0r0, l10r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close91 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close92 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close93 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux5c0 : (aux5 = (0 : ℚ))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4b, aux5b, aux5c0, l0r0, l10r0, l11r0, l13r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l6r0, l7r0, l9r0]
  have close94 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c1, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c2r0, l6r0, l7r0, l9r0]
  have close95 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2c1, aux3c1, aux4c1, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c3r0, l6r0, l7r0, l9r0]
  have close96 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1a, aux1c1, aux2c1, aux3c1, aux4c1, aux5c1, l0r0, l10r0, l11r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c4r0, l6r0, l7r0, l9r0]
  have close97 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = («ph» + (1 : ℚ)))) (aux3c1 : (aux3 = (((2 : ℚ) * «r») + «ph» + aux2))) (aux4c1 : (aux4 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux5c1 : (aux5 = aux4)) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c1, aux3c1, aux4c1, aux5a, aux5c1, l0r0, l10r0, l11r0, l12r0, l13r0, l14r0, l15r0, l17r0, l19r0, l20r0, l22r0, l23r0, l2r0, l4r0, l5c5r0, l7r0, l9r0]
  rcases aux1c with aux1c0 | aux1c1
  · rcases aux2c with aux2c0 | aux2c1
    · rcases aux4c with aux4c0 | aux4c1
      · rcases aux3c with aux3c0 | aux3c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close2 aux1c0 aux2c0 aux3c0 aux5c0 l5c2r0
            · exact close3 aux1c0 aux2c0 aux3c0 aux5c0 l5c3r0
            · exact close4 aux1c0 aux2c0 aux3c0 aux5c0 l5c4r0
            · exact close5 aux1c0 aux2c0 aux3c0 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close6 aux1c0 aux2c0 aux3c0 aux4c0 aux5c1 l5c2r0
            · exact close7 aux1c0 aux2c0 aux3c0 aux4c0 aux5c1 l5c3r0
            · exact close8 aux1c0 aux2c0 aux3c0 aux4c0 aux5c1 l5c4r0
            · exact close9 aux1c0 aux2c0 aux3c0 aux4c0 aux5c1 l5c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close10 aux1c0 aux2c0 aux3c1 aux5c0 l5c2r0
            · exact close11 aux1c0 aux2c0 aux3c1 aux5c0 l5c3r0
            · exact close12 aux1c0 aux2c0 aux3c1 aux5c0 l5c4r0
            · exact close13 aux1c0 aux2c0 aux3c1 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close14 aux1c0 aux2c0 aux3c1 aux4c0 aux5c1 l5c2r0
            · exact close15 aux1c0 aux2c0 aux3c1 aux4c0 aux5c1 l5c3r0
            · exact close16 aux1c0 aux2c0 aux3c1 aux4c0 aux5c1 l5c4r0
            · exact close17 aux1c0 aux2c0 aux3c1 aux4c0 aux5c1 l5c5r0
      · exact close18 aux1c0 aux2c0 aux4c1
    · rcases aux3c with aux3c0 | aux3c1
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close19 aux1c0 aux3c0 aux5c0 l5c2r0
            · exact close20 aux1c0 aux3c0 aux5c0 l5c3r0
            · exact close21 aux1c0 aux3c0 aux5c0 l5c4r0
            · exact close22 aux1c0 aux3c0 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close23 aux1c0 aux3c0 aux4c0 aux5c1 l5c2r0
            · exact close24 aux1c0 aux3c0 aux4c0 aux5c1 l5c3r0
            · exact close25 aux1c0 aux3c0 aux4c0 aux5c1 l5c4r0
            · exact close26 aux1c0 aux3c0 aux4c0 aux5c1 l5c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close19 aux1c0 aux3c0 aux5c0 l5c2r0
            · exact close20 aux1c0 aux3c0 aux5c0 l5c3r0
            · exact close21 aux1c0 aux3c0 aux5c0 l5c4r0
            · exact close22 aux1c0 aux3c0 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close27 aux1c0 aux3c0 aux4c1 aux5c1 l5c2r0
            · exact close28 aux1c0 aux3c0 aux4c1 aux5c1 l5c3r0
            · exact close29 aux1c0 aux3c0 aux4c1 aux5c1 l5c4r0
            · exact close30 aux1c0 aux3c0 aux4c1 aux5c1 l5c5r0
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close31 aux1c0 aux2c1 aux3c1 aux5c0 l5c2r0
            · exact close32 aux1c0 aux2c1 aux3c1 aux5c0 l5c3r0
            · exact close33 aux1c0 aux2c1 aux3c1 aux5c0 l5c4r0
            · exact close34 aux1c0 aux2c1 aux3c1 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close35 aux1c0 aux2c1 aux3c1 aux4c0 aux5c1 l5c2r0
            · exact close36 aux1c0 aux2c1 aux3c1 aux4c0 aux5c1 l5c3r0
            · exact close37 aux1c0 aux2c1 aux3c1 aux4c0 aux5c1 l5c4r0
            · exact close38 aux1c0 aux2c1 aux3c1 aux4c0 aux5c1 l5c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close31 aux1c0 aux2c1 aux3c1 aux5c0 l5c2r0
            · exact close32 aux1c0 aux2c1 aux3c1 aux5c0 l5c3r0
            · exact close33 aux1c0 aux2c1 aux3c1 aux5c0 l5c4r0
            · exact close34 aux1c0 aux2c1 aux3c1 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close39 aux1c0 aux2c1 aux3c1 aux4c1 aux5c1 l5c2r0
            · exact close40 aux1c0 aux2c1 aux3c1 aux4c1 aux5c1 l5c3r0
            · exact close41 aux1c0 aux2c1 aux3c1 aux4c1 aux5c1 l5c4r0
            · exact close42 aux1c0 aux2c1 aux3c1 aux4c1 aux5c1 l5c5r0
  · rcases aux2c with aux2c0 | aux2c1
    · rcases aux3c with aux3c0 | aux3c1
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close43 aux1c1 aux2c0 aux3c0 aux5c0 l5c2r0
            · exact close44 aux1c1 aux2c0 aux3c0 aux5c0 l5c3r0
            · exact close45 aux1c1 aux3c0 aux4c0 aux5c0 l5c4r0
            · exact close46 aux1c1 aux3c0 aux4c0 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close47 aux1c1 aux2c0 aux3c0 aux4c0 aux5c1 l5c2r0
            · exact close48 aux1c1 aux2c0 aux3c0 aux4c0 aux5c1 l5c3r0
            · exact close49 aux1c1 aux2c0 aux3c0 aux4c0 aux5c1 l5c4r0
            · exact close50 aux1c1 aux2c0 aux3c0 aux4c0 aux5c1 l5c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close43 aux1c1 aux2c0 aux3c0 aux5c0 l5c2r0
            · exact close44 aux1c1 aux2c0 aux3c0 aux5c0 l5c3r0
            · exact close51 aux1c1 aux2c0 aux3c0 aux5c0 l5c4r0
            · exact close52 aux1c1 aux2c0 aux3c0 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close53 aux1c1 aux2c0 aux3c0 aux4c1 aux5c1 l5c2r0
            · exact close54 aux1c1 aux2c0 aux3c0 aux4c1 aux5c1 l5c3r0
            · exact close55 aux1c1 aux2c0 aux3c0 aux4c1 aux5c1 l5c4r0
            · exact close56 aux1c1 aux2c0 aux3c0 aux4c1 aux5c1 l5c5r0
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close57 aux1c1 aux2c0 aux3c1 aux5c0 l5c2r0
            · exact close58 aux1c1 aux2c0 aux3c1 aux5c0 l5c3r0
            · exact close59 aux1c1 aux2c0 aux3c1 aux5c0 l5c4r0
            · exact close60 aux1c1 aux2c0 aux3c1 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close61 aux1c1 aux2c0 aux3c1 aux4c0 aux5c1 l5c2r0
            · exact close62 aux1c1 aux2c0 aux3c1 aux4c0 aux5c1 l5c3r0
            · exact close63 aux1c1 aux2c0 aux3c1 aux4c0 aux5c1 l5c4r0
            · exact close64 aux1c1 aux2c0 aux3c1 aux4c0 aux5c1 l5c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close57 aux1c1 aux2c0 aux3c1 aux5c0 l5c2r0
            · exact close58 aux1c1 aux2c0 aux3c1 aux5c0 l5c3r0
            · exact close59 aux1c1 aux2c0 aux3c1 aux5c0 l5c4r0
            · exact close60 aux1c1 aux2c0 aux3c1 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close65 aux1c1 aux2c0 aux3c1 aux4c1 aux5c1 l5c2r0
            · exact close66 aux1c1 aux2c0 aux3c1 aux4c1 aux5c1 l5c3r0
            · exact close67 aux1c1 aux2c0 aux3c1 aux4c1 aux5c1 l5c4r0
            · exact close68 aux1c1 aux2c0 aux3c1 aux4c1 aux5c1 l5c5r0
    · rcases aux3c with aux3c0 | aux3c1
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close69 aux1c1 aux3c0 aux4c0 aux5c0 l5c2r0
            · exact close70 aux1c1 aux3c0 aux5c0 l5c3r0
            · exact close45 aux1c1 aux3c0 aux4c0 aux5c0 l5c4r0
            · exact close71 aux1c1 aux3c0 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close72 aux1c1 aux2c1 aux3c0 aux4c0 aux5c1 l5c2r0
            · exact close73 aux1c1 aux2c1 aux3c0 aux4c0 aux5c1 l5c3r0
            · exact close74 aux1c1 aux2c1 aux3c0 aux4c0 aux5c1 l5c4r0
            · exact close75 aux1c1 aux2c1 aux3c0 aux4c0 aux5c1 l5c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close76 aux1c1 aux3c0 aux5c0 l5c2r0
            · exact close70 aux1c1 aux3c0 aux5c0 l5c3r0
            · exact close77 aux1c1 aux3c0 aux5c0 l5c4r0
            · exact close78 aux1c1 aux3c0 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close79 aux1c1 aux3c0 aux4c1 aux5c1 l5c2r0
            · exact close80 aux1c1 aux3c0 aux4c1 aux5c1 l5c3r0
            · exact close81 aux1c1 aux3c0 aux4c1 aux5c1 l5c4r0
            · exact close82 aux1c1 aux3c0 aux4c1 aux5c1 l5c5r0
      · rcases aux4c with aux4c0 | aux4c1
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close83 aux1c1 aux2c1 aux3c1 aux5c0 l5c2r0
            · exact close84 aux1c1 aux2c1 aux3c1 aux4c0 aux5c0 l5c3r0
            · exact close85 aux1c1 aux2c1 aux3c1 aux4c0 aux5c0 l5c4r0
            · exact close86 aux1c1 aux2c1 aux3c1 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close87 aux1c1 aux2c1 aux3c1 aux4c0 aux5c1 l5c2r0
            · exact close88 aux1c1 aux2c1 aux3c1 aux4c0 aux5c1 l5c3r0
            · exact close89 aux1c1 aux2c1 aux3c1 aux4c0 aux5c1 l5c4r0
            · exact close90 aux1c1 aux2c1 aux3c1 aux4c0 aux5c1 l5c5r0
        · rcases aux5c with aux5c0 | aux5c1
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close83 aux1c1 aux2c1 aux3c1 aux5c0 l5c2r0
            · exact close91 aux1c1 aux2c1 aux3c1 aux5c0 l5c3r0
            · exact close92 aux1c1 aux2c1 aux3c1 aux5c0 l5c4r0
            · exact close93 aux1c1 aux2c1 aux3c1 aux5c0 l5c5r0
          · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
            · exact close0 l5c0r0
            · exact close1 l5c1r0
            · exact close94 aux1c1 aux2c1 aux3c1 aux4c1 aux5c1 l5c2r0
            · exact close95 aux1c1 aux2c1 aux3c1 aux4c1 aux5c1 l5c3r0
            · exact close96 aux1c1 aux2c1 aux3c1 aux4c1 aux5c1 l5c4r0
            · exact close97 aux1c1 aux2c1 aux3c1 aux4c1 aux5c1 l5c5r0


theorem core_total_small («t» «l» «a» «h» «ph» «eps» «k» «r» «E» «xi» «d1» «dy» «dp» «fo» «d2» «B» «n0» «n1» «n3» «exceptional» «wf» «z0» «z1» «z2» «z3» «z5» «z6» «z7» «z8» «z9» «z10» : ℚ)
    (h0 : («wf» ≥ (5242874 : ℚ)))
    (h1 : («n0» ≥ (0 : ℚ)))
    (h2 : («exceptional» ≥ (0 : ℚ)))
    (h3 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h4 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h5 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)))
    (h6 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)))
    (h7 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)))
    (h8 : («eps» = (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))))
    (h9 : («z5» ≥ (0 : ℚ)))
    (h10 : («n0» = ((2097152 : ℚ) * «z0»)))
    (h11 : («n1» = ((2097152 : ℚ) * «z1»)))
    (h12 : («n3» = ((2097152 : ℚ) * «z3»)))
    (h13 : («wf» = («t» + (5242874 : ℚ))))
    (h14 : (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)))
    (h15 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)))
    (h16 : («n3» > (0 : ℚ)))
    (h17 : ((«l» + «n3») > (150 : ℚ)))
    (h18 : (((24 : ℚ) * (((1048576 : ℚ) + «ph») - «E» - «k»)) ≤ (((20 : ℚ) * («dp» + «d2»)) + ((3 : ℚ) * («d1» - ((2 : ℚ) * «d2»))) + ((24 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ))))) + ((168 : ℚ) * «n1») + ((224 : ℚ) * «n0») + ((-24 : ℚ) * «exceptional») + ((-240 : ℚ) * «n3»))))
    (h19 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)))
    (h20 : ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)))
    (h21 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))))
    (h22 : ((«dp» + «r») ≤ («dy» + (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ)))))))
    (h23 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h24 : («d2» ≤ «fo»))
    (h25 : («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))))
    (h26 : («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))))
    (h27 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))))
    (h28 : («l» = («n0» + «n1»)))
    (h29 : («ph» = («d1» + ((2 : ℚ) * «dy»))))
    (h30 : («xi» = (max (0 : ℚ) (max ((«a» + ((4 : ℚ) * «eps»)) - «t») ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»)))))
    (h31 : ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)))
    : False := by
  let aux0 : ℚ := (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))
  have aux0a : ((0 : ℚ) ≤ aux0) := le_max_left _ _
  let aux1 : ℚ := (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
  have aux1b : (((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) ≤ aux1) := le_max_right _ _
  have aux1c : aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)) ∨ aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) := max_choice _ _
  let aux2 : ℚ := (max ((«a» + ((4 : ℚ) * «eps»)) - «t») ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))
  have aux2b : (((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t») ≤ aux2) := le_max_right _ _
  have aux2c : aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t») ∨ aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t») := max_choice _ _
  let aux3 : ℚ := (max (0 : ℚ) aux2)
  have aux3b : (aux2 ≤ aux3) := le_max_right _ _
  have aux3c : aux3 = (0 : ℚ) ∨ aux3 = aux2 := max_choice _ _
  change («wf» ≥ (5242874 : ℚ)) at h0
  have l0r0 : («wf» ≥ (5242874 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≥ (0 : ℚ)) at h1
  have l1r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («exceptional» ≥ (0 : ℚ)) at h2
  have l2r0 : («exceptional» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h3
  have l3r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h4
  have l4 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) at h5
  have l5r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) at h6
  have l6r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) at h7
  have l7r0 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change («eps» = aux0) at h8
  have l8r0 : («eps» = aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change («z5» ≥ (0 : ℚ)) at h9
  have l9r0 : («z5» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change («n0» = ((2097152 : ℚ) * «z0»)) at h10
  have l10r0 : («n0» = ((2097152 : ℚ) * «z0»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change («n1» = ((2097152 : ℚ) * «z1»)) at h11
  have l11r0 : («n1» = ((2097152 : ℚ) * «z1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change («n3» = ((2097152 : ℚ) * «z3»)) at h12
  have l12r0 : («n3» = ((2097152 : ℚ) * «z3»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change («wf» = («t» + (5242874 : ℚ))) at h13
  have l13r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)) at h14
  have l14r0 : (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) at h15
  have l15r0 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change («n3» > (0 : ℚ)) at h16
  have l16r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change ((«l» + «n3») > (150 : ℚ)) at h17
  have l17r0 : ((«l» + «n3») > (150 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change (((24 : ℚ) * (((1048576 : ℚ) + «ph») - «E» - «k»)) ≤ (((20 : ℚ) * («dp» + «d2»)) + ((3 : ℚ) * («d1» - ((2 : ℚ) * «d2»))) + ((24 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ))))) + ((168 : ℚ) * «n1») + ((224 : ℚ) * «n0») + ((-24 : ℚ) * «exceptional») + ((-240 : ℚ) * «n3»))) at h18
  have l18r0 : (((24 : ℚ) * (((1048576 : ℚ) + «ph») - «E» - «k»)) ≤ (((20 : ℚ) * («dp» + «d2»)) + ((3 : ℚ) * («d1» - ((2 : ℚ) * «d2»))) + ((24 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ))))) + ((168 : ℚ) * «n1») + ((224 : ℚ) * «n0») + ((-24 : ℚ) * «exceptional») + ((-240 : ℚ) * «n3»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) at h19
  have l19r0 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)) at h20
  have l20r0 : ((((2 : ℚ) * «ph») + «eps» + (3 : ℚ)) ≤ ((2 : ℚ) * «t»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) at h21
  have l21r0 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change ((«dp» + «r») ≤ («dy» + aux1)) at h22
  have l22r0 : ((«dp» + «r») ≤ («dy» + aux1)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change ((«h» + (2 : ℚ)) ≤ «t») at h23
  have l23r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  change («d2» ≤ «fo») at h24
  have l24r0 : («d2» ≤ «fo») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h24
  change («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))) at h25
  have l25r0 : («r» ≤ («B» - ((1 : ℚ) / (4 : ℚ)))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h25
  change («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))) at h26
  have l26r0 : («B» = (((«t» + «xi») - «a» - (4 : ℚ)) / (4 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h26
  change («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) at h27
  have l27r0 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h27
  change («l» = («n0» + «n1»)) at h28
  have l28r0 : («l» = («n0» + «n1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h28
  change («ph» = («d1» + ((2 : ℚ) * «dy»))) at h29
  have l29r0 : («ph» = («d1» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h29
  change («xi» = aux3) at h30
  have l30r0 : («xi» = aux3) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h30
  change ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)) at h31
  have l31r0 : ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h31
  have close0 (l4c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l11r0, l12r0, l14r0, l15r0, l16r0, l3r0, l4c0r0, l5r0, l6r0, l7r0, l9r0]
  have close1 (l4c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l11r0, l12r0, l14r0, l15r0, l16r0, l3r0, l4c1r0, l5r0, l6r0, l7r0, l9r0]
  have close2 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l4c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l27r0, l28r0, l29r0, l2r0, l31r0, l4c2r0, l8r0]
  have close3 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l4c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l27r0, l28r0, l29r0, l2r0, l31r0, l4c3r0, l8r0]
  have close4 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l4c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l27r0, l28r0, l29r0, l2r0, l31r0, l4c4r0, l8r0]
  have close5 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c0 : (aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l4c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c0, aux2b, aux2c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l27r0, l28r0, l29r0, l2r0, l31r0, l4c5r0, l8r0]
  have close6 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (0 : ℚ))) (l4c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux3c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c2r0, l8r0]
  have close7 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (0 : ℚ))) (l4c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux3c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c3r0, l8r0]
  have close8 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (0 : ℚ))) (l4c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux3c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c4r0, l8r0]
  have close9 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux3c0 : (aux3 = (0 : ℚ))) (l4c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1b, aux1c0, aux3c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c5r0, l8r0]
  have close10 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux3c1 : (aux3 = aux2)) (l4c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c1, aux3c1, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c2r0]
  have close11 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux3c1 : (aux3 = aux2)) (l4c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c1, aux3c1, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c3r0]
  have close12 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux3c1 : (aux3 = aux2)) (l4c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c1, aux3c1, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c4r0]
  have close13 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (aux2c1 : (aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux3c1 : (aux3 = aux2)) (l4c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2c1, aux3c1, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c5r0]
  have close14 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l4c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l23r0, l24r0, l27r0, l28r0, l29r0, l2r0, l31r0, l4c2r0, l8r0]
  have close15 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l4c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l23r0, l24r0, l27r0, l28r0, l29r0, l2r0, l31r0, l4c3r0, l8r0]
  have close16 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l4c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l23r0, l24r0, l27r0, l28r0, l29r0, l2r0, l31r0, l4c4r0, l8r0]
  have close17 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c0 : (aux2 = ((«a» + ((4 : ℚ) * «eps»)) - «t»))) (l4c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux2c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l23r0, l24r0, l27r0, l28r0, l29r0, l2r0, l31r0, l4c5r0, l8r0]
  have close18 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (0 : ℚ))) (l4c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux3b, aux3c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c2r0, l8r0]
  have close19 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (0 : ℚ))) (l4c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux3b, aux3c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c3r0, l8r0]
  have close20 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (0 : ℚ))) (l4c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux3b, aux3c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c4r0, l8r0]
  have close21 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux3c0 : (aux3 = (0 : ℚ))) (l4c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, aux3b, aux3c0, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c5r0, l8r0]
  have close22 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux3c1 : (aux3 = aux2)) (l4c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c1, aux3c1, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c2r0]
  have close23 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux3c1 : (aux3 = aux2)) (l4c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c1, aux3c1, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c3r0]
  have close24 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux3c1 : (aux3 = aux2)) (l4c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c1, aux3c1, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c4r0]
  have close25 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (aux2c1 : (aux2 = ((«h» + (2 : ℚ) + ((2 : ℚ) * «eps»)) - «t»))) (aux3c1 : (aux3 = aux2)) (l4c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c1, aux2c1, aux3c1, l13r0, l16r0, l17r0, l18r0, l19r0, l1r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l29r0, l2r0, l30r0, l31r0, l4c5r0]
  rcases aux1c with aux1c0 | aux1c1
  · rcases aux2c with aux2c0 | aux2c1
    · rcases l4 with l4c0r0 | l4c1r0 | l4c2r0 | l4c3r0 | l4c4r0 | l4c5r0
      · exact close0 l4c0r0
      · exact close1 l4c1r0
      · exact close2 aux1c0 aux2c0 l4c2r0
      · exact close3 aux1c0 aux2c0 l4c3r0
      · exact close4 aux1c0 aux2c0 l4c4r0
      · exact close5 aux1c0 aux2c0 l4c5r0
    · rcases aux3c with aux3c0 | aux3c1
      · rcases l4 with l4c0r0 | l4c1r0 | l4c2r0 | l4c3r0 | l4c4r0 | l4c5r0
        · exact close0 l4c0r0
        · exact close1 l4c1r0
        · exact close6 aux1c0 aux3c0 l4c2r0
        · exact close7 aux1c0 aux3c0 l4c3r0
        · exact close8 aux1c0 aux3c0 l4c4r0
        · exact close9 aux1c0 aux3c0 l4c5r0
      · rcases l4 with l4c0r0 | l4c1r0 | l4c2r0 | l4c3r0 | l4c4r0 | l4c5r0
        · exact close0 l4c0r0
        · exact close1 l4c1r0
        · exact close10 aux1c0 aux2c1 aux3c1 l4c2r0
        · exact close11 aux1c0 aux2c1 aux3c1 l4c3r0
        · exact close12 aux1c0 aux2c1 aux3c1 l4c4r0
        · exact close13 aux1c0 aux2c1 aux3c1 l4c5r0
  · rcases aux2c with aux2c0 | aux2c1
    · rcases l4 with l4c0r0 | l4c1r0 | l4c2r0 | l4c3r0 | l4c4r0 | l4c5r0
      · exact close0 l4c0r0
      · exact close1 l4c1r0
      · exact close14 aux1c1 aux2c0 l4c2r0
      · exact close15 aux1c1 aux2c0 l4c3r0
      · exact close16 aux1c1 aux2c0 l4c4r0
      · exact close17 aux1c1 aux2c0 l4c5r0
    · rcases aux3c with aux3c0 | aux3c1
      · rcases l4 with l4c0r0 | l4c1r0 | l4c2r0 | l4c3r0 | l4c4r0 | l4c5r0
        · exact close0 l4c0r0
        · exact close1 l4c1r0
        · exact close18 aux1c1 aux3c0 l4c2r0
        · exact close19 aux1c1 aux3c0 l4c3r0
        · exact close20 aux1c1 aux3c0 l4c4r0
        · exact close21 aux1c1 aux3c0 l4c5r0
      · rcases l4 with l4c0r0 | l4c1r0 | l4c2r0 | l4c3r0 | l4c4r0 | l4c5r0
        · exact close0 l4c0r0
        · exact close1 l4c1r0
        · exact close22 aux1c1 aux2c1 aux3c1 l4c2r0
        · exact close23 aux1c1 aux2c1 aux3c1 l4c3r0
        · exact close24 aux1c1 aux2c1 aux3c1 l4c4r0
        · exact close25 aux1c1 aux2c1 aux3c1 l4c5r0

theorem core_total_w16 («t» «a» «h» «ph» «eps» «k» «r» «E» «d1» «dy» «dp» «fo» «d2» «n0» «n1» «n3» «exceptional» «wf» «z0» «z1» «z2» «z3» «z5» «z6» «z7» «z8» «z9» «z10» : ℚ)
    (h0 : («wf» ≥ (5242874 : ℚ)))
    (h1 : («n0» ≥ (0 : ℚ)))
    (h2 : («n1» ≥ (0 : ℚ)))
    (h3 : («exceptional» ≥ (0 : ℚ)))
    (h4 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h5 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h6 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)))
    (h7 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)))
    (h8 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)))
    (h9 : («eps» = (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))))
    (h10 : («z5» ≥ (0 : ℚ)))
    (h11 : («n0» = ((2097152 : ℚ) * «z0»)))
    (h12 : («n1» = ((2097152 : ℚ) * «z1»)))
    (h13 : («n3» = ((2097152 : ℚ) * «z3»)))
    (h14 : («wf» = («t» + (5242874 : ℚ))))
    (h15 : (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)))
    (h16 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)))
    (h17 : («n3» > (0 : ℚ)))
    (h18 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)))
    (h19 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)))
    (h20 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))))
    (h21 : ((«dp» + «r») ≤ («dy» + (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ)))))))
    (h22 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h23 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((2 : ℚ) * ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»)))) + ((2 : ℚ) * «exceptional») + ((17 : ℚ) * «n3») + ((-7 : ℚ) * «n1») + ((-12 : ℚ) * «n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»))) + «exceptional» + ((9 : ℚ) * «n3») + ((-4 : ℚ) * «n1») + ((-7 : ℚ) * «n0»))) ≤ (0 : ℚ)))
    (h24 : («a» ≤ «t»))
    (h25 : («d2» ≤ «fo»))
    (h26 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))))
    (h27 : («ph» = («d1» + ((2 : ℚ) * «dy»))))
    (h28 : ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)))
    : False := by
  let aux0 : ℚ := (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))
  have aux0a : ((0 : ℚ) ≤ aux0) := le_max_left _ _
  let aux1 : ℚ := (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
  have aux1c : aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)) ∨ aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) := max_choice _ _
  let aux2 : ℚ := (max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((2 : ℚ) * ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»)))) + ((2 : ℚ) * «exceptional») + ((17 : ℚ) * «n3») + ((-7 : ℚ) * «n1») + ((-12 : ℚ) * «n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»))) + «exceptional» + ((9 : ℚ) * «n3») + ((-4 : ℚ) * «n1») + ((-7 : ℚ) * «n0»)))
  have aux2b : ((((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»))) + «exceptional» + ((9 : ℚ) * «n3») + ((-4 : ℚ) * «n1») + ((-7 : ℚ) * «n0»)) ≤ aux2) := le_max_right _ _
  change («wf» ≥ (5242874 : ℚ)) at h0
  have l0r0 : («wf» ≥ (5242874 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≥ (0 : ℚ)) at h1
  have l1r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («n1» ≥ (0 : ℚ)) at h2
  have l2r0 : («n1» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change («exceptional» ≥ (0 : ℚ)) at h3
  have l3r0 : («exceptional» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h4
  have l4r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h5
  have l5 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) at h6
  have l6r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) at h7
  have l7r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) at h8
  have l8r0 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change («eps» = aux0) at h9
  have l9r0 : («eps» = aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change («z5» ≥ (0 : ℚ)) at h10
  have l10r0 : («z5» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change («n0» = ((2097152 : ℚ) * «z0»)) at h11
  have l11r0 : («n0» = ((2097152 : ℚ) * «z0»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change («n1» = ((2097152 : ℚ) * «z1»)) at h12
  have l12r0 : («n1» = ((2097152 : ℚ) * «z1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change («n3» = ((2097152 : ℚ) * «z3»)) at h13
  have l13r0 : («n3» = ((2097152 : ℚ) * «z3»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change («wf» = («t» + (5242874 : ℚ))) at h14
  have l14r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)) at h15
  have l15r0 : (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) at h16
  have l16r0 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change («n3» > (0 : ℚ)) at h17
  have l17r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) at h18
  have l18r0 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) at h19
  have l19r0 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) at h20
  have l20r0 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change ((«dp» + «r») ≤ («dy» + aux1)) at h21
  have l21r0 : ((«dp» + «r») ≤ («dy» + aux1)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change ((«h» + (2 : ℚ)) ≤ «t») at h22
  have l22r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change (aux2 ≤ (0 : ℚ)) at h23
  have l23r0 : (aux2 ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  change («a» ≤ «t») at h24
  have l24r0 : («a» ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h24
  change («d2» ≤ «fo») at h25
  have l25r0 : («d2» ≤ «fo») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h25
  change («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) at h26
  have l26r0 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h26
  change («ph» = («d1» + ((2 : ℚ) * «dy»))) at h27
  have l27r0 : («ph» = («d1» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h27
  change ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)) at h28
  have l28r0 : ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h28
  have close0 (l5c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l4r0, l5c0r0, l6r0, l7r0, l8r0]
  have close1 (l5c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l4r0, l5c1r0, l6r0, l7r0, l8r0]
  have close2 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, l14r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c2r0]
  have close3 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, l14r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c3r0]
  have close4 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, l14r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c4r0]
  have close5 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, l14r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c5r0]
  have close6 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, l14r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c2r0, l9r0]
  have close7 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, l14r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c3r0, l9r0]
  have close8 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, l14r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c4r0, l9r0]
  have close9 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, l14r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c5r0, l9r0]
  rcases aux1c with aux1c0 | aux1c1
  · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
    · exact close0 l5c0r0
    · exact close1 l5c1r0
    · exact close2 aux1c0 l5c2r0
    · exact close3 aux1c0 l5c3r0
    · exact close4 aux1c0 l5c4r0
    · exact close5 aux1c0 l5c5r0
  · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
    · exact close0 l5c0r0
    · exact close1 l5c1r0
    · exact close6 aux1c1 l5c2r0
    · exact close7 aux1c1 l5c3r0
    · exact close8 aux1c1 l5c4r0
    · exact close9 aux1c1 l5c5r0

theorem core_total_w32 («t» «a» «h» «ph» «eps» «k» «r» «E» «d1» «dy» «dp» «fo» «d2» «n0» «n1» «n3» «exceptional» «wf» «z0» «z1» «z2» «z3» «z5» «z6» «z7» «z8» «z9» «z10» : ℚ)
    (h0 : («wf» ≥ (5242874 : ℚ)))
    (h1 : («n0» ≥ (0 : ℚ)))
    (h2 : («n1» ≥ (0 : ℚ)))
    (h3 : («exceptional» ≥ (0 : ℚ)))
    (h4 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)))
    (h5 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))))
    (h6 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)))
    (h7 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)))
    (h8 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)))
    (h9 : («eps» = (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))))
    (h10 : («z5» ≥ (0 : ℚ)))
    (h11 : («n0» = ((2097152 : ℚ) * «z0»)))
    (h12 : («n1» = ((2097152 : ℚ) * «z1»)))
    (h13 : («n3» = ((2097152 : ℚ) * «z3»)))
    (h14 : («wf» = («t» + (5242874 : ℚ))))
    (h15 : (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)))
    (h16 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)))
    (h17 : («n3» > (0 : ℚ)))
    (h18 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)))
    (h19 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)))
    (h20 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))))
    (h21 : ((«dp» + «r») ≤ («dy» + (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ)))))))
    (h22 : ((«h» + (2 : ℚ)) ≤ «t»))
    (h23 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((2 : ℚ) * ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»)))) + ((2 : ℚ) * «exceptional») + ((17 : ℚ) * «n3») + ((-7 : ℚ) * «n1») + ((-12 : ℚ) * «n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»))) + «exceptional» + ((9 : ℚ) * «n3») + ((-4 : ℚ) * «n1») + ((-7 : ℚ) * «n0»))) ≤ (0 : ℚ)))
    (h24 : («a» ≤ «t»))
    (h25 : («d2» ≤ «fo»))
    (h26 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))))
    (h27 : («ph» = («d1» + ((2 : ℚ) * «dy»))))
    (h28 : ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)))
    : False := by
  let aux0 : ℚ := (max (0 : ℚ) (((2097152 : ℚ) * («z10» - «z9»)) - (1048575 : ℚ)))
  have aux0a : ((0 : ℚ) ≤ aux0) := le_max_left _ _
  let aux1 : ℚ := (max ((«t» / (2 : ℚ)) - (2 : ℚ)) ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
  have aux1c : aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)) ∨ aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))) := max_choice _ _
  let aux2 : ℚ := (max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((2 : ℚ) * ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»)))) + ((2 : ℚ) * «exceptional») + ((17 : ℚ) * «n3») + ((-7 : ℚ) * «n1») + ((-12 : ℚ) * «n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»))) + «exceptional» + ((9 : ℚ) * «n3») + ((-4 : ℚ) * «n1») + ((-7 : ℚ) * «n0»)))
  have aux2b : ((((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * («dp» + «d2»)) - ((«k» / (2 : ℚ)) - (((1048576 : ℚ) + «ph») - «E» - «k»))) + «exceptional» + ((9 : ℚ) * «n3») + ((-4 : ℚ) * «n1») + ((-7 : ℚ) * «n0»)) ≤ aux2) := le_max_right _ _
  change («wf» ≥ (5242874 : ℚ)) at h0
  have l0r0 : («wf» ≥ (5242874 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h0
  change («n0» ≥ (0 : ℚ)) at h1
  have l1r0 : («n0» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h1
  change («n1» ≥ (0 : ℚ)) at h2
  have l2r0 : («n1» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h2
  change («exceptional» ≥ (0 : ℚ)) at h3
  have l3r0 : («exceptional» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h3
  change ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) at h4
  have l4r0 : ((«exceptional» + ((3 : ℚ) * «n3»)) ≤ (29999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h4
  change (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) > (0 : ℚ)))) at h5
  have l5 : ((((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ)) ∨ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ)) ∨ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h5
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) at h6
  have l6r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z2») + ((1 : ℚ) * «z7»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h6
  change (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) at h7
  have l7r0 : (((0 : ℚ) + ((-(1 : ℚ)) * «z3») + ((1 : ℚ) * «z8»)) ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h7
  change (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) at h8
  have l8r0 : (((0 : ℚ) + ((1 : ℚ) * «z0») + ((1 : ℚ) * «z1») + ((1 : ℚ) * «z2») + ((1 : ℚ) * «z3»)) ≤ (1 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h8
  change («eps» = aux0) at h9
  have l9r0 : («eps» = aux0) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h9
  change («z5» ≥ (0 : ℚ)) at h10
  have l10r0 : («z5» ≥ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h10
  change («n0» = ((2097152 : ℚ) * «z0»)) at h11
  have l11r0 : («n0» = ((2097152 : ℚ) * «z0»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h11
  change («n1» = ((2097152 : ℚ) * «z1»)) at h12
  have l12r0 : («n1» = ((2097152 : ℚ) * «z1»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h12
  change («n3» = ((2097152 : ℚ) * «z3»)) at h13
  have l13r0 : («n3» = ((2097152 : ℚ) * «z3»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h13
  change («wf» = («t» + (5242874 : ℚ))) at h14
  have l14r0 : («wf» = («t» + (5242874 : ℚ))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h14
  change (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)) at h15
  have l15r0 : (((2097152 : ℚ) * («z5» + «z6» + «z7» + «z8»)) ≤ (1482999 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h15
  change (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) at h16
  have l16r0 : (((«wf» + ((2097152 : ℚ) * «z5»)) - ((2097152 : ℚ) * («z6» + ((3 : ℚ) * «z7») + ((5 : ℚ) * «z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h16
  change («n3» > (0 : ℚ)) at h17
  have l17r0 : («n3» > (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h17
  change ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) at h18
  have l18r0 : ((((2 : ℚ) * «dp») + «d1» + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h18
  change ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) at h19
  have l19r0 : ((((2 : ℚ) * «ph») + (1 : ℚ)) ≤ («a» + «h»)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h19
  change ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) at h20
  have l20r0 : ((«a» + («d1» - ((2 : ℚ) * «d2»)) + ((4 : ℚ) * ((«k» + «r») - ((524288 : ℚ) + ((«fo» - «d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * («t» - (267126 : ℚ))))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h20
  change ((«dp» + «r») ≤ («dy» + aux1)) at h21
  have l21r0 : ((«dp» + «r») ≤ («dy» + aux1)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h21
  change ((«h» + (2 : ℚ)) ≤ «t») at h22
  have l22r0 : ((«h» + (2 : ℚ)) ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h22
  change (aux2 ≤ (0 : ℚ)) at h23
  have l23r0 : (aux2 ≤ (0 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h23
  change («a» ≤ «t») at h24
  have l24r0 : («a» ≤ «t») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h24
  change («d2» ≤ «fo») at h25
  have l25r0 : («d2» ≤ «fo») := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h25
  change («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) at h26
  have l26r0 : («E» = (((2 : ℚ) * «d1») + ((2 : ℚ) * «dy») + «dp» + (-«fo») + ((2 : ℚ) * «r»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h26
  change («ph» = («d1» + ((2 : ℚ) * «dy»))) at h27
  have l27r0 : («ph» = («d1» + ((2 : ℚ) * «dy»))) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h27
  change ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)) at h28
  have l28r0 : ((«d1» - ((2 : ℚ) * «fo»)) ≥ (16 : ℚ)) := by
    simpa only [not_and_or, not_or, not_le, not_lt] using h28
  have close0 (l5c0r0 : (((356161991 : ℚ) + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l4r0, l5c0r0, l6r0, l7r0, l8r0]
  have close1 (l5c1r0 : (((361404866 : ℚ) + ((-(1 : ℚ)) * «wf») + ((-(214 : ℚ)) * «n0») + ((-(214 : ℚ)) * «n1») + ((938 : ℚ) * «n3») + ((-(214 : ℚ)) * «exceptional»)) < (0 : ℚ))) : False := by
    linarith only [l0r0, l10r0, l11r0, l12r0, l13r0, l15r0, l16r0, l17r0, l4r0, l5c1r0, l6r0, l7r0, l8r0]
  have close2 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, l14r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c2r0]
  have close3 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, l14r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c3r0]
  have close4 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, l14r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c4r0]
  have close5 (aux1c0 : (aux1 = ((«t» / (2 : ℚ)) - (2 : ℚ)))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux1c0, aux2b, l14r0, l17r0, l18r0, l19r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c5r0]
  have close6 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l5c2r0 : (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * «wf») + ((487866514646810 : ℚ) * «n0») + ((243873668698644 : ℚ) * «n1») + ((-(167009307299242 : ℚ)) * «n3») + ((3114141268 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, l14r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c2r0, l9r0]
  have close7 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l5c3r0 : (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * «wf») + ((487869227714668 : ℚ) * «n0») + ((243876697327468 : ℚ) * «n1») + ((-(166948913217032 : ℚ)) * «n3») + ((6458172892 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, l14r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c3r0, l9r0]
  have close8 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l5c4r0 : (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * «wf») + ((975733023046454 : ℚ) * «n0») + ((487747334274488 : ℚ) * «n1») + ((-(334018612459906 : ℚ)) * «n3») + ((6228282536 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, l14r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c4r0, l9r0]
  have close9 (aux1c1 : (aux1 = ((((«h» + «t») - «ph») / (2 : ℚ)) - («eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))) (l5c5r0 : (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * «wf») + ((975738449182170 : ℚ) * «n0») + ((487753391532136 : ℚ) * «n1») + ((-(333897824295486 : ℚ)) * «n3») + ((12916345784 : ℚ) * «exceptional»)) ≤ (0 : ℚ))) : False := by
    linarith only [aux0a, aux1c1, aux2b, l14r0, l17r0, l18r0, l1r0, l20r0, l21r0, l22r0, l23r0, l24r0, l25r0, l26r0, l27r0, l28r0, l2r0, l3r0, l5c5r0, l9r0]
  rcases aux1c with aux1c0 | aux1c1
  · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
    · exact close0 l5c0r0
    · exact close1 l5c1r0
    · exact close2 aux1c0 l5c2r0
    · exact close3 aux1c0 l5c3r0
    · exact close4 aux1c0 l5c4r0
    · exact close5 aux1c0 l5c5r0
  · rcases l5 with l5c0r0 | l5c1r0 | l5c2r0 | l5c3r0 | l5c4r0 | l5c5r0
    · exact close0 l5c0r0
    · exact close1 l5c1r0
    · exact close6 aux1c1 l5c2r0
    · exact close7 aux1c1 l5c3r0
    · exact close8 aux1c1 l5c4r0
    · exact close9 aux1c1 l5c5r0


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NonzeroP0
