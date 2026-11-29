import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroBoundRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSingleTotalCores
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields.SupportSingle
open B6401Params B6407IntFarkas B6407Table4Common B6407Table4NonK
open NonzeroP0
set_option maxHeartbeats 6000000
set_option maxRecDepth 8500
attribute [local irreducible] pointA

private theorem actualRow0 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow0) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (z (0 : Fin 23))) + ((-(1 : ℚ)) * (z (1 : Fin 23))) + ((-(1 : ℚ)) * (z (2 : Fin 23))) + ((-(1 : ℚ)) * (z (3 : Fin 23)))) ≤ (-(1 : ℚ))) := by
  norm_num [aRow0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow2 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow2) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (z (1 : Fin 23))) + ((1 : ℚ) * (z (15 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow3 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow3) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (z (1 : Fin 23))) + ((1 : ℚ) * (z (6 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow5 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow5) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (z (2 : Fin 23))) + ((1 : ℚ) * (z (16 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow6 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow6) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (z (2 : Fin 23))) + ((1 : ℚ) * (z (7 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow8 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow8) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (z (3 : Fin 23))) + ((1 : ℚ) * (z (17 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow9 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow9) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (z (3 : Fin 23))) + ((1 : ℚ) * (z (8 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow21 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow21) :
    (((0 : ℚ) + ((1048576 : ℚ) * (z (10 : Fin 23))) + ((2097152 : ℚ) * (z (12 : Fin 23))) + ((-(1048576 : ℚ)) * (z (22 : Fin 23)))) ≤ (-(3670001 : ℚ))) := by
  norm_num [aRow21, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow22 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow22) :
    (((0 : ℚ) + ((524288 : ℚ) * (z (9 : Fin 23))) + ((1048576 : ℚ) * (z (14 : Fin 23))) + ((-(524288 : ℚ)) * (z (22 : Fin 23)))) ≤ (-(1048561 : ℚ))) := by
  norm_num [aRow22, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow24 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow24) :
    (((0 : ℚ) + ((524288 : ℚ) * (z (9 : Fin 23))) + ((1048576 : ℚ) * (z (12 : Fin 23))) + ((-(524288 : ℚ)) * (z (22 : Fin 23)))) ≤ (-(2097137 : ℚ))) := by
  norm_num [aRow24, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow28 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow28) :
    (((0 : ℚ) + ((1048576 : ℚ) * (z (1 : Fin 23))) + ((4194304 : ℚ) * (z (2 : Fin 23))) + ((8388608 : ℚ) * (z (3 : Fin 23))) + ((4194304 : ℚ) * (z (4 : Fin 23))) + ((1048576 : ℚ) * (z (9 : Fin 23))) + ((-(1048576 : ℚ)) * (z (15 : Fin 23))) + ((-(2097152 : ℚ)) * (z (16 : Fin 23))) + ((-(2097152 : ℚ)) * (z (17 : Fin 23))) + ((-(1048576 : ℚ)) * (z (22 : Fin 23)))) ≤ (-(3145713 : ℚ))) := by
  norm_num [aRow28, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem actualRow30 (z : Fin 23 → ℚ) (sat : RowSatLe z aRow30) :
    (((0 : ℚ) + ((1 : ℚ) * (z (0 : Fin 23))) + ((1 : ℚ) * (z (1 : Fin 23))) + ((1 : ℚ) * (z (2 : Fin 23))) + ((1 : ℚ) * (z (3 : Fin 23)))) ≤ (1 : ℚ)) := by
  norm_num [aRow30, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

structure SupportedRegion0 (x : Assignment) : Prop where
  h4 : (x.«n0» ≥ (0 : ℚ))
  h5 : (x.«n0» ≤ (3499 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h12 : (x.«wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * x.«n3»)))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h87 : (x.«n1» ≤ (x.«t» + (6999 : ℚ)))
  h92 : (x.«n3» > (0 : ℚ))
  region23 : ((((2 : ℚ) * x.«fo») + (1 : ℚ)) ≤ x.«d1»)
  region34 : ((((3 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E»)) + ((18 : ℚ) * (max ((524288 : ℚ) - x.«B» - x.«dz») (((524288 : ℚ) + x.«d1» + x.«dy») - (x.«E» / (2 : ℚ)))))) ≤ (((18 : ℚ) * x.«k») + ((4 : ℚ) * x.«a») + ((6 : ℚ) * x.«d2») + (((60 : ℚ) * x.«n0») + ((56 : ℚ) * x.«n1») + ((-3 : ℚ) * x.«exceptional») + ((-79 : ℚ) * x.«n3»))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region10 : ((x.«k» + x.«eps» + (5 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region29 : (((x.«a» + x.«r» + x.«fo») - x.«d1» - x.«dy») ≤ (max ((x.«t» / (2 : ℚ)) - (1 : ℚ)) ((((x.«a» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ)))))
  region17 : (x.«E» ≤ (max (((2 : ℚ) * x.«ph») + ((2 : ℚ) * x.«B»)) (((2 : ℚ) * x.«r») + x.«ph» + (max ((x.«a» + x.«h») / (2 : ℚ)) (x.«ph» + (1 : ℚ))))))
  region16 : (x.«E» ≤ (max x.«k» (((2 : ℚ) * x.«a») + ((4 : ℚ) * x.«r»))))
  region4 : (x.«a» ≤ x.«t»)
  region14 : (x.«r» ≤ (x.«B» - ((1 : ℚ) / (4 : ℚ))))
  region20 : ((x.«a» + x.«h») = (((2 : ℚ) * x.«d1») + ((4 : ℚ) * x.«dy») + x.«mm»))
  region13 : (x.«B» = (((x.«t» + x.«xi») - x.«a» - (4 : ℚ)) / (4 : ℚ)))
  region32 : (x.«d1» = (((2 : ℚ) * x.«d2») + ((4 : ℚ) * x.«dy») + x.«mm»))
  region33 : (x.«fo» = (x.«d2» + ((2 : ℚ) * x.«dy»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region12 : (x.«xi» = (max (0 : ℚ) (max ((x.«a» + ((4 : ℚ) * x.«eps»)) - x.«t») ((x.«h» + (2 : ℚ) + ((2 : ℚ) * x.«eps»)) - x.«t»))))

private theorem prove0 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion0 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_P0 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«xi» y.«d1» y.«dy» y.«fo» y.«dz» y.«d2» y.«mm» y.«B» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z9» y.«z10»
    needed.h4 needed.h5 needed.h8 needed.h10 needed.h12 needed.h13 degree.h59 degree.h67 needed.h83 needed.h87 needed.h92 needed.region23 needed.region34 needed.region5 needed.region10 needed.region29 needed.region17 needed.region16 needed.region4 needed.region14 needed.region20 needed.region13 needed.region32 needed.region33 needed.region18 needed.region12

structure SupportedRegion1 (x : Assignment) : Prop where
  h1 : (x.«wf» ≤ (5538540 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h5 : (x.«n0» ≤ (3499 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h87 : (x.«n1» ≤ (x.«t» + (6999 : ℚ)))
  h92 : (x.«n3» > (0 : ℚ))
  region35 : (((2 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E»)) ≤ (((2 : ℚ) * x.«k») + ((2 : ℚ) * x.«dp») + x.«d1» + (((9 : ℚ) * x.«n0») + ((8 : ℚ) * x.«n1») + ((-3 : ℚ) * x.«exceptional») + ((-15 : ℚ) * x.«n3»))))
  region36 : ((((2 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E»)) + ((2 : ℚ) * ((524288 : ℚ) - x.«B» - x.«dz»))) ≤ (((4 : ℚ) * x.«k») + x.«dp» + x.«d2» + (((14 : ℚ) * x.«n0») + ((14 : ℚ) * x.«n1») + ((0 : ℚ) * x.«exceptional») + ((-20 : ℚ) * x.«n3»))))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region9 : ((((2 : ℚ) * x.«ph») + x.«eps» + (3 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region27 : ((((4 : ℚ) * x.«dz») + ((2 : ℚ) * x.«d2»)) ≤ x.«d1»)
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region10 : ((x.«k» + x.«eps» + (5 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region11 : (((524288 : ℚ) - x.«k» - (x.«a» / (2 : ℚ)) - ((3 : ℚ) * x.«l»)) ≤ x.«r»)
  region17 : (x.«E» ≤ (max (((2 : ℚ) * x.«ph») + ((2 : ℚ) * x.«B»)) (((2 : ℚ) * x.«r») + x.«ph» + (max ((x.«a» + x.«h») / (2 : ℚ)) (x.«ph» + (1 : ℚ))))))
  region4 : (x.«a» ≤ x.«t»)
  region14 : (x.«r» ≤ (x.«B» - ((1 : ℚ) / (4 : ℚ))))
  region13 : (x.«B» = (((x.«t» + x.«xi») - x.«a» - (4 : ℚ)) / (4 : ℚ)))
  region38 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region12 : (x.«xi» = (max (0 : ℚ) (max ((x.«a» + ((4 : ℚ) * x.«eps»)) - x.«t») ((x.«h» + (2 : ℚ) + ((2 : ℚ) * x.«eps»)) - x.«t»))))

private theorem prove1 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion1 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_Pnon y.«t» y.«l» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«xi» y.«d1» y.«dy» y.«dp» y.«dz» y.«d2» y.«B» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z9» y.«z10»
    needed.h1 needed.h4 needed.h5 needed.h6 needed.h8 needed.h10 needed.h13 degree.h59 needed.h83 needed.h87 needed.h92 needed.region35 needed.region36 needed.region8 needed.region9 needed.region27 needed.region34 needed.region5 needed.region10 needed.region11 needed.region17 needed.region4 needed.region14 needed.region13 needed.region38 needed.region18 needed.region12

structure SupportedRegion2 (x : Assignment) : Prop where
  h1 : (x.«wf» ≤ (5538540 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h5 : (x.«n0» ≤ (3499 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h87 : (x.«n1» ≤ (x.«t» + (6999 : ℚ)))
  h92 : (x.«n3» > (0 : ℚ))
  region35 : (((2 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E»)) ≤ (((2 : ℚ) * x.«k») + x.«dp» + (x.«d1» / (2 : ℚ)) + (((8 : ℚ) * x.«n0») + ((8 : ℚ) * x.«n1») + ((-2 : ℚ) * x.«exceptional») + ((-12 : ℚ) * x.«n3»))))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region10 : ((x.«k» + x.«eps» + (5 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region11 : (((524288 : ℚ) - x.«k» - (x.«a» / (2 : ℚ)) - ((3 : ℚ) * x.«l»)) ≤ x.«r»)
  region4 : (x.«a» ≤ x.«t»)
  region37 : (x.«l» = (x.«n0» + x.«n1»))

private theorem prove2 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion2 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_phi1 y.«t» y.«l» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dp» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z9» y.«z10» y.«z12» y.«z14» y.«z22»
    needed.h1 needed.h4 needed.h5 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow21 (pointA S) (tab.2 aRow21 (by simp [aRows]))) (actualRow22 (pointA S) (tab.2 aRow22 (by simp [aRows]))) degree.h59 degree.h60 degree.h62 degree.h67 needed.h82 needed.h83 needed.h87 needed.h92 needed.region35 needed.region32 needed.region5 needed.region10 needed.region11 needed.region4 needed.region37

structure SupportedRegion3 (x : Assignment) : Prop where
  h4 : (x.«n0» ≥ (0 : ℚ))
  h5 : (x.«n0» ≤ (3499 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h12 : (x.«wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * x.«n3»)))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h87 : (x.«n1» ≤ (x.«t» + (6999 : ℚ)))
  h92 : (x.«n3» > (0 : ℚ))
  region35 : (((2 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E»)) ≤ (((2 : ℚ) * x.«k») + x.«dp» + (x.«d1» / (2 : ℚ)) + (((10 : ℚ) * x.«n0») + ((8 : ℚ) * x.«n1») + ((-2 : ℚ) * x.«exceptional») + ((-12 : ℚ) * x.«n3»))))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region9 : ((((2 : ℚ) * x.«ph») + x.«eps» + (3 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region10 : ((x.«k» + x.«eps» + (5 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region11 : (((524288 : ℚ) - x.«k» - (x.«a» / (2 : ℚ)) - ((3 : ℚ) * x.«l»)) ≤ x.«r»)
  region17 : (x.«E» ≤ (max (((2 : ℚ) * x.«ph») + ((2 : ℚ) * x.«B»)) (((2 : ℚ) * x.«r») + x.«ph» + (max ((x.«a» + x.«h») / (2 : ℚ)) (x.«ph» + (1 : ℚ))))))
  region4 : (x.«a» ≤ x.«t»)
  region14 : (x.«r» ≤ (x.«B» - ((1 : ℚ) / (4 : ℚ))))
  region13 : (x.«B» = (((x.«t» + x.«xi») - x.«a» - (4 : ℚ)) / (4 : ℚ)))
  region37 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region12 : (x.«xi» = (max (0 : ℚ) (max ((x.«a» + ((4 : ℚ) * x.«eps»)) - x.«t») ((x.«h» + (2 : ℚ) + ((2 : ℚ) * x.«eps»)) - x.«t»))))
  region22 : (x.«d1» ≥ (-x.«l»))
  region33 : (x.«dp» ≥ (0 : ℚ))

private theorem prove3 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion3 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_phi2 y.«t» y.«l» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«xi» y.«d1» y.«dy» y.«dp» y.«B» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z9» y.«z10»
    needed.h4 needed.h5 needed.h8 needed.h10 needed.h12 needed.h13 degree.h59 needed.h83 needed.h87 needed.h92 needed.region35 needed.region8 needed.region9 needed.region34 needed.region5 needed.region10 needed.region11 needed.region17 needed.region4 needed.region14 needed.region13 needed.region37 needed.region18 needed.region12 needed.region22 needed.region33

structure SupportedRegion4 (x : Assignment) : Prop where
  h4 : (x.«n0» ≥ (0 : ℚ))
  h5 : (x.«n0» ≤ (3499 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h12 : (x.«wf» ≤ ((5518542 : ℚ) + ((2 : ℚ) * x.«n3»)))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h87 : (x.«n1» ≤ (x.«t» + (6999 : ℚ)))
  h92 : (x.«n3» > (0 : ℚ))
  region35 : (((2 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E»)) ≤ (((2 : ℚ) * x.«k») + x.«dp» + (x.«d1» / (2 : ℚ)) + (((10 : ℚ) * x.«n0») + ((8 : ℚ) * x.«n1») + ((-2 : ℚ) * x.«exceptional») + ((-12 : ℚ) * x.«n3»))))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region9 : ((((2 : ℚ) * x.«ph») + x.«eps» + (3 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region10 : ((x.«k» + x.«eps» + (5 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region11 : (((524288 : ℚ) - x.«k» - (x.«a» / (2 : ℚ)) - ((3 : ℚ) * x.«l»)) ≤ x.«r»)
  region17 : (x.«E» ≤ (max (((2 : ℚ) * x.«ph») + ((2 : ℚ) * x.«B»)) (((2 : ℚ) * x.«r») + x.«ph» + (max ((x.«a» + x.«h») / (2 : ℚ)) (x.«ph» + (1 : ℚ))))))
  region4 : (x.«a» ≤ x.«t»)
  region14 : (x.«r» ≤ (x.«B» - ((1 : ℚ) / (4 : ℚ))))
  region13 : (x.«B» = (((x.«t» + x.«xi») - x.«a» - (4 : ℚ)) / (4 : ℚ)))
  region37 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region12 : (x.«xi» = (max (0 : ℚ) (max ((x.«a» + ((4 : ℚ) * x.«eps»)) - x.«t») ((x.«h» + (2 : ℚ) + ((2 : ℚ) * x.«eps»)) - x.«t»))))
  region22 : (x.«d1» ≥ (-x.«l»))
  region33 : (x.«dp» ≥ (0 : ℚ))

private theorem prove4 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion4 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_phi2 y.«t» y.«l» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«xi» y.«d1» y.«dy» y.«dp» y.«B» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z9» y.«z10»
    needed.h4 needed.h5 needed.h8 needed.h10 needed.h12 needed.h13 degree.h59 needed.h83 needed.h87 needed.h92 needed.region35 needed.region8 needed.region9 needed.region34 needed.region5 needed.region10 needed.region11 needed.region17 needed.region4 needed.region14 needed.region13 needed.region37 needed.region18 needed.region12 needed.region22 needed.region33

structure SupportedRegion5 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  h93 : ((x.«l» + x.«n3») > (150 : ℚ))
  region49 : (((24 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((20 : ℚ) * (x.«dp» + x.«d2»)) + ((3 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((24 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ))))) + ((168 : ℚ) * x.«n1») + ((224 : ℚ) * x.«n0») + ((-24 : ℚ) * x.«exceptional») + ((-240 : ℚ) * x.«n3»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region9 : ((((2 : ℚ) * x.«ph») + x.«eps» + (3 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region14 : (x.«r» ≤ (x.«B» - ((1 : ℚ) / (4 : ℚ))))
  region13 : (x.«B» = (((x.«t» + x.«xi») - x.«a» - (4 : ℚ)) / (4 : ℚ)))
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region12 : (x.«xi» = (max (0 : ℚ) (max ((x.«a» + ((4 : ℚ) * x.«eps»)) - x.«t») ((x.«h» + (2 : ℚ) + ((2 : ℚ) * x.«eps»)) - x.«t»))))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove5 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion5 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_small y.«t» y.«l» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«xi» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«B» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.h93 needed.region49 needed.region32 needed.region9 needed.region52 needed.region34 needed.region5 needed.region28 needed.region14 needed.region13 needed.region37 needed.region40 needed.region18 needed.region12 needed.region36

structure SupportedRegion6 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  h93 : ((x.«l» + x.«n3») > (150 : ℚ))
  region49 : (((24 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((20 : ℚ) * (x.«dp» + x.«d2»)) + ((3 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((24 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ))))) + ((168 : ℚ) * x.«n1») + ((224 : ℚ) * x.«n0») + ((-24 : ℚ) * x.«exceptional») + ((-240 : ℚ) * x.«n3»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region9 : ((((2 : ℚ) * x.«ph») + x.«eps» + (3 : ℚ)) ≤ ((2 : ℚ) * x.«t»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region14 : (x.«r» ≤ (x.«B» - ((1 : ℚ) / (4 : ℚ))))
  region13 : (x.«B» = (((x.«t» + x.«xi») - x.«a» - (4 : ℚ)) / (4 : ℚ)))
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region12 : (x.«xi» = (max (0 : ℚ) (max ((x.«a» + ((4 : ℚ) * x.«eps»)) - x.«t») ((x.«h» + (2 : ℚ) + ((2 : ℚ) * x.«eps»)) - x.«t»))))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove6 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion6 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_small y.«t» y.«l» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«xi» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«B» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.h93 needed.region49 needed.region32 needed.region9 needed.region52 needed.region34 needed.region5 needed.region28 needed.region14 needed.region13 needed.region37 needed.region40 needed.region18 needed.region12 needed.region36

structure SupportedRegion7 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region51 : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove7 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion7 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 needed.region51 needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion8 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove8 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion8 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion9 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove9 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion9 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion10 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((63 : ℚ) / (64 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove10 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion10 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 64 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion11 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove11 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion11 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion12 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove12 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion12 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion13 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove13 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion13 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion14 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((127 : ℚ) / (128 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove14 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion14 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 128 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion15 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove15 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion15 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion16 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove16 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion16 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion17 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove17 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion17 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion18 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((255 : ℚ) / (256 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove18 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion18 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 256 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion19 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove19 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion19 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion20 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove20 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion20 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion21 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove21 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion21 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion22 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((511 : ℚ) / (512 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove22 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion22 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 512 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion23 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove23 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion23 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion24 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove24 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion24 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion25 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove25 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion25 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion26 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((1023 : ℚ) / (1024 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove26 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion26 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 1024 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion27 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove27 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion27 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion28 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove28 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion28 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion29 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove29 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion29 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion30 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((2047 : ℚ) / (2048 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove30 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion30 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 2048 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion31 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove31 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion31 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion32 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove32 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion32 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion33 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove33 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion33 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion34 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((4095 : ℚ) / (4096 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove34 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion34 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 4096 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion35 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove35 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion35 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion36 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove36 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion36 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion37 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove37 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion37 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion38 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((8191 : ℚ) / (8192 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove38 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion38 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 8192 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion39 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove39 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion39 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion40 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove40 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion40 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion41 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove41 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion41 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion42 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((16383 : ℚ) / (16384 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove42 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion42 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 16384 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion43 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove43 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion43 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion44 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove44 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion44 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion45 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove45 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion45 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion46 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((32767 : ℚ) / (32768 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove46 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion46 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 32768 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion47 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove47 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion47 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion48 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove48 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion48 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion49 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove49 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion49 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion50 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((65535 : ℚ) / (65536 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove50 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion50 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 65536 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion51 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove51 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion51 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion52 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove52 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion52 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion53 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove53 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion53 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion54 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((131071 : ℚ) / (131072 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove54 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion54 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 131072 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion55 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove55 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion55 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion56 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove56 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion56 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion57 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove57 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion57 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion58 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((262143 : ℚ) / (262144 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove58 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion58 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 262144 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion59 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove59 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion59 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion60 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove60 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion60 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion61 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove61 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion61 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

structure SupportedRegion62 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region50 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region40 : (x.«l» = (x.«n0» + x.«n1»))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region48 : (((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) ≥ (((4 : ℚ) * x.«n3») - ((2 : ℚ) * x.«n1») - ((3 : ℚ) * x.«n0»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))
  region51 : ((((((524287 : ℚ) / (524288 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + ((4 : ℚ) * x.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - x.«n0») ≤ ((((x.«k» / (2 : ℚ)) - (x.«dp» + x.«d2»)) + ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((x.«dp» + x.«d2») - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) + ((6 : ℚ) * x.«n0») + ((3 : ℚ) * x.«n1») + ((-1 : ℚ) * x.«exceptional») + ((-6 : ℚ) * x.«n3»)) / (2 : ℚ))) + ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * x.«l»)))

private theorem prove62 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion62 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  have gp : 0 ≤ (524288 : ℚ) + (y.fo-y.d2) / 2 := by
    linarith only [needed.region28]
  have stronger := fourth_factor_monotone 524288 _ (by norm_num) gp
  have relaxed : ((((((31 : ℚ) / (32 : ℚ)) * ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + ((4 : ℚ) * y.«n3»)) - (((3 : ℚ) / (2 : ℚ)) * (y.«dp» + y.«d2»)) - y.«n0») ≤ ((((y.«k» / (2 : ℚ)) - (y.«dp» + y.«d2»)) + ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((3 : ℚ) * ((((y.«dp» + y.«d2») - (((1048576 : ℚ) + y.«ph») - y.«E» - y.«k»)) + ((6 : ℚ) * y.«n0») + ((3 : ℚ) * y.«n1») + ((-1 : ℚ) * y.«exceptional») + ((-6 : ℚ) * y.«n3»)) / (2 : ℚ))) + ((y.«k» + y.«r») - ((524288 : ℚ) + ((y.«fo» - y.«d2») / (2 : ℚ)))) + (y.«d1» - ((2 : ℚ) * y.«d2»)) + ((4 : ℚ) * y.«l»))) := by
    linarith only [stronger, needed.region51]
  exact core_total_fourth y.«t» y.«l» y.«a» y.«h» y.«ph» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z12» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow3 (pointA S) (tab.2 aRow3 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow24 (pointA S) (tab.2 aRow24 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h60 degree.h67 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h86 needed.h92 needed.region32 needed.region50 needed.region5 relaxed needed.region4 needed.region28 needed.region37 needed.region40 needed.region18 needed.region48 needed.region36

structure SupportedRegion63 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region51 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region52 : ((max (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((15 : ℚ) / (16 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove63 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion63 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w32 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region51 needed.region34 needed.region5 needed.region52 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion64 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h8 : (x.«exceptional» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region52 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region53 : ((max (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((2 : ℚ) * ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)))) + ((2 : ℚ) * x.«exceptional») + ((17 : ℚ) * x.«n3») + ((-7 : ℚ) * x.«n1») + ((-12 : ℚ) * x.«n0»)) (((((7 : ℚ) / (8 : ℚ)) * ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))) - (((3 : ℚ) / (2 : ℚ)) * (x.«dp» + x.«d2»)) - ((x.«k» / (2 : ℚ)) - (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»))) + x.«exceptional» + ((9 : ℚ) * x.«n3») + ((-4 : ℚ) * x.«n1») + ((-7 : ℚ) * x.«n0»))) ≤ (0 : ℚ))
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))
  region36 : ((x.«d1» - ((2 : ℚ) * x.«fo»)) ≥ (16 : ℚ))

private theorem prove64 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion64 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_w16 y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10»
    needed.h0 needed.h4 needed.h6 needed.h8 needed.h10 needed.h13 (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h83 needed.h84 needed.h86 needed.h92 needed.region32 needed.region8 needed.region52 needed.region34 needed.region5 needed.region53 needed.region4 needed.region28 needed.region37 needed.region18 needed.region36

structure SupportedRegion65 (x : Assignment) : Prop where
  h0 : (x.«wf» ≥ (5242874 : ℚ))
  h4 : (x.«n0» ≥ (0 : ℚ))
  h6 : (x.«n1» ≥ (0 : ℚ))
  h10 : ((x.«exceptional» + ((3 : ℚ) * x.«n3»)) ≤ (29999 : ℚ))
  h13 : (¬ ((((356161991 : ℚ) + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((361404866 : ℚ) + ((-(1 : ℚ)) * x.«wf») + ((-(214 : ℚ)) * x.«n0») + ((-(214 : ℚ)) * x.«n1») + ((938 : ℚ) * x.«n3») + ((-(214 : ℚ)) * x.«exceptional»)) ≥ (0 : ℚ)) ∧ (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * x.«wf») + ((487866514646810 : ℚ) * x.«n0») + ((243873668698644 : ℚ) * x.«n1») + ((-(167009307299242 : ℚ)) * x.«n3») + ((3114141268 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * x.«wf») + ((487869227714668 : ℚ) * x.«n0») + ((243876697327468 : ℚ) * x.«n1») + ((-(166948913217032 : ℚ)) * x.«n3») + ((6458172892 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * x.«wf») + ((975733023046454 : ℚ) * x.«n0») + ((487747334274488 : ℚ) * x.«n1») + ((-(334018612459906 : ℚ)) * x.«n3») + ((6228282536 : ℚ) * x.«exceptional»)) > (0 : ℚ)) ∧ (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * x.«wf») + ((975738449182170 : ℚ) * x.«n0») + ((487753391532136 : ℚ) * x.«n1») + ((-(333897824295486 : ℚ)) * x.«n3») + ((12916345784 : ℚ) * x.«exceptional»)) > (0 : ℚ))))
  h77 : (x.«n0» = ((2097152 : ℚ) * x.«z0»))
  h78 : (x.«n1» = ((2097152 : ℚ) * x.«z1»))
  h79 : (x.«n3» = ((2097152 : ℚ) * x.«z3»))
  h82 : (x.«wf» = ((1048575 : ℚ) * x.«z22»))
  h83 : (x.«wf» = (x.«t» + (5242874 : ℚ)))
  h84 : (((2097152 : ℚ) * (x.«z5» + x.«z6» + x.«z7» + x.«z8»)) ≤ (1482999 : ℚ))
  h86 : (((x.«wf» + ((2097152 : ℚ) * x.«z5»)) - ((2097152 : ℚ) * (x.«z6» + ((3 : ℚ) * x.«z7») + ((5 : ℚ) * x.«z8»))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
  h92 : (x.«n3» > (0 : ℚ))
  region51 : (((56 : ℚ) * (((1048576 : ℚ) + x.«ph») - x.«E» - x.«k»)) ≤ (((48 : ℚ) * (x.«dp» + x.«d2»)) + ((7 : ℚ) * (x.«d1» - ((2 : ℚ) * x.«d2»))) + ((8 : ℚ) * x.«exceptional») + ((-336 : ℚ) * x.«n3») + ((224 : ℚ) * x.«n1») + ((336 : ℚ) * x.«n0»)))
  region32 : ((((2 : ℚ) * x.«dp») + x.«d1» + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region8 : ((((2 : ℚ) * x.«ph») + (1 : ℚ)) ≤ (x.«a» + x.«h»))
  region53 : ((x.«a» + (x.«d1» - ((2 : ℚ) * x.«d2»)) + ((4 : ℚ) * ((x.«k» + x.«r») - ((524288 : ℚ) + ((x.«fo» - x.«d2») / (2 : ℚ)))))) ≤ ((306958 : ℚ) + ((9 : ℚ) * (x.«t» - (267126 : ℚ)))))
  region34 : ((x.«dp» + x.«r») ≤ (x.«dy» + (max ((x.«t» / (2 : ℚ)) - (2 : ℚ)) ((((x.«h» + x.«t») - x.«ph») / (2 : ℚ)) - (x.«eps» / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))))
  region5 : ((x.«h» + (2 : ℚ)) ≤ x.«t»)
  region4 : (x.«a» ≤ x.«t»)
  region28 : (x.«d2» ≤ x.«fo»)
  region37 : (x.«E» = (((2 : ℚ) * x.«d1») + ((2 : ℚ) * x.«dy») + x.«dp» + (-x.«fo») + ((2 : ℚ) * x.«r»)))
  region18 : (x.«ph» = (x.«d1» + ((2 : ℚ) * x.«dy»)))

private theorem prove65 {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion65 (withTableA S (withFieldA G x))) : False := by
  let y := withTableA S (withFieldA G x)
  have degree := field_rows G Pnonzero x
  have tab := realizeA_gate S Pnonzero gate window
  exact core_total_loss y.«t» y.«a» y.«h» y.«ph» y.«eps» y.«k» y.«r» y.«E» y.«d1» y.«dy» y.«dp» y.«fo» y.«d2» y.«n0» y.«n1» y.«n3» y.«exceptional» y.«wf» y.«z0» y.«z1» y.«z2» y.«z3» y.«z4» y.«z5» y.«z6» y.«z7» y.«z8» y.«z9» y.«z10» y.«z15» y.«z16» y.«z17» y.«z22»
    needed.h0 needed.h4 needed.h6 needed.h10 needed.h13 (actualRow0 (pointA S) (tab.2 aRow0 (by simp [aRows]))) (actualRow2 (pointA S) (tab.2 aRow2 (by simp [aRows]))) (actualRow5 (pointA S) (tab.2 aRow5 (by simp [aRows]))) (actualRow6 (pointA S) (tab.2 aRow6 (by simp [aRows]))) (actualRow8 (pointA S) (tab.2 aRow8 (by simp [aRows]))) (actualRow9 (pointA S) (tab.2 aRow9 (by simp [aRows]))) (actualRow28 (pointA S) (tab.2 aRow28 (by simp [aRows]))) (actualRow30 (pointA S) (tab.2 aRow30 (by simp [aRows]))) degree.h59 degree.h64 (tab.1 4) (tab.1 5) needed.h77 needed.h78 needed.h79 needed.h82 needed.h83 needed.h84 needed.h86 needed.h92 needed.region51 needed.region32 needed.region8 needed.region53 needed.region34 needed.region5 needed.region4 needed.region28 needed.region37 needed.region18

def SupportedRegion (i : Fin 66) : Assignment → Prop :=
  ![SupportedRegion0, SupportedRegion1, SupportedRegion2, SupportedRegion3, SupportedRegion4, SupportedRegion5, SupportedRegion6, SupportedRegion7, SupportedRegion8, SupportedRegion9, SupportedRegion10, SupportedRegion11, SupportedRegion12, SupportedRegion13, SupportedRegion14, SupportedRegion15, SupportedRegion16, SupportedRegion17, SupportedRegion18, SupportedRegion19, SupportedRegion20, SupportedRegion21, SupportedRegion22, SupportedRegion23, SupportedRegion24, SupportedRegion25, SupportedRegion26, SupportedRegion27, SupportedRegion28, SupportedRegion29, SupportedRegion30, SupportedRegion31, SupportedRegion32, SupportedRegion33, SupportedRegion34, SupportedRegion35, SupportedRegion36, SupportedRegion37, SupportedRegion38, SupportedRegion39, SupportedRegion40, SupportedRegion41, SupportedRegion42, SupportedRegion43, SupportedRegion44, SupportedRegion45, SupportedRegion46, SupportedRegion47, SupportedRegion48, SupportedRegion49, SupportedRegion50, SupportedRegion51, SupportedRegion52, SupportedRegion53, SupportedRegion54, SupportedRegion55, SupportedRegion56, SupportedRegion57, SupportedRegion58, SupportedRegion59, SupportedRegion60, SupportedRegion61, SupportedRegion62, SupportedRegion63, SupportedRegion64, SupportedRegion65] i

theorem excludeSupported {D : KerD45Data} (S : KerD45Syzygy D) (G : Geometry S)
    (x : Assignment) (i : Fin 66) (window : Window D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (needed : SupportedRegion i (withTableA S (withFieldA G x))) : False := by
  fin_cases i
  · exact prove0 S G x window Pnonzero gate needed
  · exact prove1 S G x window Pnonzero gate needed
  · exact prove2 S G x window Pnonzero gate needed
  · exact prove3 S G x window Pnonzero gate needed
  · exact prove4 S G x window Pnonzero gate needed
  · exact prove5 S G x window Pnonzero gate needed
  · exact prove6 S G x window Pnonzero gate needed
  · exact prove7 S G x window Pnonzero gate needed
  · exact prove8 S G x window Pnonzero gate needed
  · exact prove9 S G x window Pnonzero gate needed
  · exact prove10 S G x window Pnonzero gate needed
  · exact prove11 S G x window Pnonzero gate needed
  · exact prove12 S G x window Pnonzero gate needed
  · exact prove13 S G x window Pnonzero gate needed
  · exact prove14 S G x window Pnonzero gate needed
  · exact prove15 S G x window Pnonzero gate needed
  · exact prove16 S G x window Pnonzero gate needed
  · exact prove17 S G x window Pnonzero gate needed
  · exact prove18 S G x window Pnonzero gate needed
  · exact prove19 S G x window Pnonzero gate needed
  · exact prove20 S G x window Pnonzero gate needed
  · exact prove21 S G x window Pnonzero gate needed
  · exact prove22 S G x window Pnonzero gate needed
  · exact prove23 S G x window Pnonzero gate needed
  · exact prove24 S G x window Pnonzero gate needed
  · exact prove25 S G x window Pnonzero gate needed
  · exact prove26 S G x window Pnonzero gate needed
  · exact prove27 S G x window Pnonzero gate needed
  · exact prove28 S G x window Pnonzero gate needed
  · exact prove29 S G x window Pnonzero gate needed
  · exact prove30 S G x window Pnonzero gate needed
  · exact prove31 S G x window Pnonzero gate needed
  · exact prove32 S G x window Pnonzero gate needed
  · exact prove33 S G x window Pnonzero gate needed
  · exact prove34 S G x window Pnonzero gate needed
  · exact prove35 S G x window Pnonzero gate needed
  · exact prove36 S G x window Pnonzero gate needed
  · exact prove37 S G x window Pnonzero gate needed
  · exact prove38 S G x window Pnonzero gate needed
  · exact prove39 S G x window Pnonzero gate needed
  · exact prove40 S G x window Pnonzero gate needed
  · exact prove41 S G x window Pnonzero gate needed
  · exact prove42 S G x window Pnonzero gate needed
  · exact prove43 S G x window Pnonzero gate needed
  · exact prove44 S G x window Pnonzero gate needed
  · exact prove45 S G x window Pnonzero gate needed
  · exact prove46 S G x window Pnonzero gate needed
  · exact prove47 S G x window Pnonzero gate needed
  · exact prove48 S G x window Pnonzero gate needed
  · exact prove49 S G x window Pnonzero gate needed
  · exact prove50 S G x window Pnonzero gate needed
  · exact prove51 S G x window Pnonzero gate needed
  · exact prove52 S G x window Pnonzero gate needed
  · exact prove53 S G x window Pnonzero gate needed
  · exact prove54 S G x window Pnonzero gate needed
  · exact prove55 S G x window Pnonzero gate needed
  · exact prove56 S G x window Pnonzero gate needed
  · exact prove57 S G x window Pnonzero gate needed
  · exact prove58 S G x window Pnonzero gate needed
  · exact prove59 S G x window Pnonzero gate needed
  · exact prove60 S G x window Pnonzero gate needed
  · exact prove61 S G x window Pnonzero gate needed
  · exact prove62 S G x window Pnonzero gate needed
  · exact prove63 S G x window Pnonzero gate needed
  · exact prove64 S G x window Pnonzero gate needed
  · exact prove65 S G x window Pnonzero gate needed

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields.SupportSingle
