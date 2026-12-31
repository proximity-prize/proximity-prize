import ProximityPrize.SubmissionLower.FastQ0
import ProximityPrize.SubmissionLower.FastQ1
import ProximityPrize.SubmissionLower.FastQ2
import ProximityPrize.SubmissionLower.FastQ3
import ProximityPrize.SubmissionLower.FastQ4
import ProximityPrize.SubmissionLower.FastQ5
import ProximityPrize.SubmissionLower.FastQ6
import ProximityPrize.SubmissionLower.FastQ7
import ProximityPrize.SubmissionLower.FastQ8
import ProximityPrize.SubmissionLower.FastQ9
import ProximityPrize.SubmissionLower.PeakAxis5x0
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog.Ridge
open Atlas71.Physical.Mixed.Numeric
theorem tail88021 : depthTail 88021 28892 = 443663901883923216 := by decide +kernel
theorem tally88021 : SecantCost.TallySums 88021 28892 17605 41638025947213440 216675606459073425972 1776128667892805239253148 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem newDrift0 : drift 88021 28892 2091702233 617120 5 1 1 17605 = 653007081928344374949406232920296 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally0 : SecantCost.tally 88021 28892 2091702233 617120 900 1 17605 = 53175700715298435677387859884124 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b0 : Wide.Book := ⟨PeakGrid.plan0,x88021_64486,4817,2091702233,1,900,1008,827,0,730,653007081928344374949406232920296,443663901883923216,666899228699645318348629840,3024,13293925178824608919346964971031⟩
theorem c0 : b0.Checked := ⟨valid88021_64486,PeakGrid.audit0,newDrift0,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 13293925178824608919346964971031 ≤ 53175700715298435677387859884124 by decide) newTally0.symm⟩
theorem newDrift1 : drift 88021 28892 2091702233 590520 5 1 2 17605 = 620105075292652226634370209591312 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally1 : SecantCost.tally 88021 28892 2091702233 590520 900 2 17605 = 50412555836001241729193098369848 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b1 : Wide.Book := ⟨PeakGrid.plan1,x88021_64486,4817,2091702233,1,900,1008,827,0,730,620105075292652226634370209591312,443663901883923216,612198944143598119179612320,3024,12603138959000310432298274592462⟩
theorem c1 : b1.Checked := ⟨valid88021_64486,PeakGrid.audit1,newDrift1,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 12603138959000310432298274592462 ≤ 50412555836001241729193098369848 by decide) newTally1.symm⟩
theorem newDrift2 : drift 88021 28892 2091702233 589095 5 1 3 17605 = 614028025632973903387970136366528 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally2 : SecantCost.tally 88021 28892 2091702233 589095 900 3 17605 = 49837101937012170840440396281572 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b2 : Wide.Book := ⟨PeakGrid.plan2,x88021_64486,4817,2091702233,1,900,1008,827,0,730,614028025632973903387970136366528,443663901883923216,613583648907313858600989844,3024,12459275484253042710110099070393⟩
theorem c2 : b2.Checked := ⟨valid88021_64486,PeakGrid.audit2,newDrift2,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 12459275484253042710110099070393 ≤ 49837101937012170840440396281572 by decide) newTally2.symm⟩
theorem newDrift3 : drift 88021 28892 2091702233 558600 5 1 4 17605 = 576975742634955087798164022644064 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally3 : SecantCost.tally 88021 28892 2091702233 558600 900 4 17605 = 46735484113591833324558372742896 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b3 : Wide.Book := ⟨PeakGrid.plan3,x88021_64486,4817,2091702233,1,900,1008,827,0,730,576975742634955087798164022644064,443663901883923216,561338668481420324684197168,3024,11683871028397958331139593185724⟩
theorem c3 : b3.Checked := ⟨valid88021_64486,PeakGrid.audit3,newDrift3,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 11683871028397958331139593185724 ≤ 46735484113591833324558372742896 by decide) newTally3.symm⟩
theorem newDrift4 : drift 88021 28892 2091702233 640640 5 1 5 17605 = 659833947553350008220232651522440 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally4 : SecantCost.tally 88021 28892 2091702233 640640 900 5 17605 = 53413083945344271518480208489420 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b4 : Wide.Book := ⟨PeakGrid.plan4,x88021_64486,4817,2091702233,1,900,1008,827,0,730,659833947553350008220232651522440,443663901883923216,669453158379995940004867448,3024,13353270986336067879620052122355⟩
theorem c4 : b4.Checked := ⟨valid88021_64486,PeakGrid.audit4,newDrift4,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 13353270986336067879620052122355 ≤ 53413083945344271518480208489420 by decide) newTally4.symm⟩
theorem newDrift5 : drift 88021 28892 2091702233 634480 5 1 6 17605 = 648711568349225787786146730284016 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally5 : SecantCost.tally 88021 28892 2091702233 634480 900 6 17605 = 52426161653435281555786765531944 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b5 : Wide.Book := ⟨PeakGrid.plan5,x88021_64486,4817,2091702233,1,900,1008,827,0,730,648711568349225787786146730284016,443663901883923216,653393215850534409664212896,3024,13106540413358820388946691382986⟩
theorem c5 : b5.Checked := ⟨valid88021_64486,PeakGrid.audit5,newDrift5,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 13106540413358820388946691382986 ≤ 52426161653435281555786765531944 by decide) newTally5.symm⟩
theorem newDrift6 : drift 88021 28892 2091702233 628320 5 1 7 17605 = 637589189145101567352060809045592 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally6 : SecantCost.tally 88021 28892 2091702233 628320 900 7 17605 = 51439239361526291593093322574468 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b6 : Wide.Book := ⟨PeakGrid.plan6,x88021_64486,4817,2091702233,1,900,1008,827,0,730,637589189145101567352060809045592,443663901883923216,627560384192372103955410520,3024,12859809840381572898273330643617⟩
theorem c6 : b6.Checked := ⟨valid88021_64486,PeakGrid.audit6,newDrift6,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 12859809840381572898273330643617 ≤ 51439239361526291593093322574468 by decide) newTally6.symm⟩
theorem newDrift7 : drift 88021 28892 2091702233 625240 5 1 8 17605 = 629748671608747856598665999081088 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally7 : SecantCost.tally 88021 28892 2091702233 625240 900 8 17605 = 50719967048538811819995968714592 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b7 : Wide.Book := ⟨PeakGrid.plan7,x88021_64486,4817,2091702233,1,900,1008,827,0,730,629748671608747856598665999081088,443663901883923216,635857011343531226785816272,3024,12679991762134702954998992178648⟩
theorem c7 : b7.Checked := ⟨valid88021_64486,PeakGrid.audit7,newDrift7,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 12679991762134702954998992178648 ≤ 50719967048538811819995968714592 by decide) newTally7.symm⟩
theorem newDrift8 : drift 88021 28892 2091702233 622160 5 1 9 17605 = 621908154072394145845271189116584 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally8 : SecantCost.tally 88021 28892 2091702233 622160 900 9 17605 = 50000694735551332046898614854716 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b8 : Wide.Book := ⟨PeakGrid.plan8,x88021_64486,4817,2091702233,1,900,1008,827,0,730,621908154072394145845271189116584,443663901883923216,644633451630883299996976392,3024,12500173683887833011724653713679⟩
theorem c8 : b8.Checked := ⟨valid88021_64486,PeakGrid.audit8,newDrift8,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 12500173683887833011724653713679 ≤ 50000694735551332046898614854716 by decide) newTally8.symm⟩
theorem newDrift9 : drift 88021 28892 2091702233 619080 5 1 10 17605 = 614067636536040435091876379152080 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally9 : SecantCost.tally 88021 28892 2091702233 619080 900 10 17605 = 49281422422563852273801260994840 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b9 : Wide.Book := ⟨PeakGrid.plan9,x88021_64486,4817,2091702233,1,900,1008,827,0,730,614067636536040435091876379152080,443663901883923216,653021258837251638353106272,3024,12320355605640963068450315248710⟩
theorem c9 : b9.Checked := ⟨valid88021_64486,PeakGrid.audit9,newDrift9,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 12320355605640963068450315248710 ≤ 49281422422563852273801260994840 by decide) newTally9.symm⟩
theorem newDrift10 : drift 88021 28892 2091702233 550000 5 1 11 17605 = 535901511833175802609386327603576 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally10 : SecantCost.tally 88021 28892 2091702233 550000 900 11 17605 = 42826793418401154152216283614964 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b10 : Wide.Book := ⟨PeakGrid.plan10,x88021_64486,4817,2091702233,1,900,1008,827,0,730,535901511833175802609386327603576,443663901883923216,490487515515357747152274392,3024,10706698354600288538054070903741⟩
theorem c10 : b10.Checked := ⟨valid88021_64486,PeakGrid.audit10,newDrift10,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 10706698354600288538054070903741 ≤ 42826793418401154152216283614964 by decide) newTally10.symm⟩
theorem newDrift11 : drift 88021 28892 2091702233 611000 5 1 12 17605 = 596340765618489059498422170376992 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally11 : SecantCost.tally 88021 28892 2091702233 611000 900 12 17605 = 47676031056481977284741458772688 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b11 : Wide.Book := ⟨PeakGrid.plan11,x88021_64486,4817,2091702233,1,900,1008,827,0,730,596340765618489059498422170376992,443663901883923216,551587706872818008063366792,3024,11919007764120494321185364693172⟩
theorem c11 : b11.Checked := ⟨valid88021_64486,PeakGrid.audit11,newDrift11,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 11919007764120494321185364693172 ≤ 47676031056481977284741458772688 by decide) newTally11.symm⟩
theorem newDrift12 : drift 88021 28892 2091702233 542080 5 1 13 17605 = 518345127236028089856487501232328 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally12 : SecantCost.tally 88021 28892 2091702233 542080 900 13 17605 = 41235305947328188783395239268012 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b12 : Wide.Book := ⟨PeakGrid.plan12,x88021_64486,4817,2091702233,1,900,1008,827,0,730,518345127236028089856487501232328,443663901883923216,540459410824605436921405068,3024,10308826486832047195848809817003⟩
theorem c12 : b12.Checked := ⟨valid88021_64486,PeakGrid.audit12,newDrift12,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 10308826486832047195848809817003 ≤ 41235305947328188783395239268012 by decide) newTally12.symm⟩
theorem newDrift13 : drift 88021 28892 2091702233 596960 5 1 14 17605 = 572263279265901243094279967058864 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally13 : SecantCost.tally 88021 28892 2091702233 596960 900 14 17605 = 45552719601318218941787925699336 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b13 : Wide.Book := ⟨PeakGrid.plan13,x88021_64486,4817,2091702233,1,900,1008,827,0,730,572263279265901243094279967058864,443663901883923216,588533271237885846376029840,3024,11388179900329554735446981424834⟩
theorem c13 : b13.Checked := ⟨valid88021_64486,PeakGrid.audit13,newDrift13,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 11388179900329554735446981424834 ≤ 45552719601318218941787925699336 by decide) newTally13.symm⟩
theorem newDrift14 : drift 88021 28892 2091702233 553280 5 1 15 17605 = 521161857927118086549956872119960 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally14 : SecantCost.tally 88021 28892 2091702233 553280 900 15 17605 = 41305333929819923033105761007460 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b14 : Wide.Book := ⟨PeakGrid.plan14,x88021_64486,4817,2091702233,1,900,1008,827,0,730,521161857927118086549956872119960,443663901883923216,528611434148326680599241402,3024,10326333482454980758276440251865⟩
theorem c14 : b14.Checked := ⟨valid88021_64486,PeakGrid.audit14,newDrift14,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 10326333482454980758276440251865 ≤ 41305333929819923033105761007460 by decide) newTally14.symm⟩
theorem newDrift15 : drift 88021 28892 2091702233 538720 5 1 16 17605 = 501088946901801566986713374679936 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally15 : SecantCost.tally 88021 28892 2091702233 538720 900 16 17605 = 39588457149943178007877529601984 := tally88021.calcTally (by decide) (by decide) (by decide +kernel)
def b15 : Wide.Book := ⟨PeakGrid.plan15,x88021_64486,4817,2091702233,1,900,1008,827,0,730,501088946901801566986713374679936,443663901883923216,497947131237037814603100576,3024,9897114287485794501969382400496⟩
theorem c15 : b15.Checked := ⟨valid88021_64486,PeakGrid.audit15,newDrift15,tail88021,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 9897114287485794501969382400496 ≤ 39588457149943178007877529601984 by decide) newTally15.symm⟩
theorem newDrift16 : drift 88021 28892 2091702233 302400 5 1 17 17605 = 244721995797008350413709865517672 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
def b16 : Uniform.Book := ⟨PeakGrid.plan16,x88021_64486,4817,2091702233,1,900,1008,827,0,730,244721995797008350413709865517672,443663901883923216,186509285603299753142578076⟩
theorem c16 : b16.Checked := ⟨valid88021_64486,PeakGrid.audit16,newDrift16,tail88021,by decide +kernel⟩
theorem newDrift17 : drift 88021 28892 2091702233 333200 5 1 18 17605 = 272981956606130246147917279566288 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
def b17 : Uniform.Book := ⟨PeakGrid.plan17,x88021_64486,4817,2091702233,1,900,1008,827,0,730,272981956606130246147917279566288,443663901883923216,217227005146573060127016112⟩
theorem c17 : b17.Checked := ⟨valid88021_64486,PeakGrid.audit17,newDrift17,tail88021,by decide +kernel⟩
theorem newDrift18 : drift 88021 28892 2091702233 342720 5 1 19 17605 = 278567236801564984088258833904184 := part850_88021_17605.calcDrift (by decide) (by decide) (by decide +kernel)
def b18 : Uniform.Book := ⟨PeakGrid.plan18,x88021_64486,4817,2091702233,1,900,1008,827,0,730,278567236801564984088258833904184,443663901883923216,234328177647956933284853888⟩
theorem c18 : b18.Checked := ⟨valid88021_64486,PeakGrid.audit18,newDrift18,tail88021,by decide +kernel⟩
theorem newDrift19 : drift 88021 28892 2091702233 320000 5 1 21 15239 = 245260563246982428538888492067676 := part850_88021_15238.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b19 : Uniform.Book := ⟨PeakGrid.plan19,x88021_64486,4817,2091702233,1,900,1008,827,0,730,245260563246982428538888492067676,443663901883923216,202944510626682799350934144⟩
theorem c19 : b19.Checked := ⟨valid88021_64486,PeakGrid.audit19,newDrift19,tail88021,by decide +kernel⟩
theorem newDrift20 : drift 88021 28892 2091702233 320000 5 1 23 13914 = 236292071077972877020261190045508 := part850_88021_13913.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b20 : Uniform.Book := ⟨PeakGrid.plan20,x88021_64486,4817,2091702233,1,900,1008,827,0,730,236292071077972877020261190045508,443663901883923216,238488488755260855777282720⟩
theorem c20 : b20.Checked := ⟨valid88021_64486,PeakGrid.audit20,newDrift20,tail88021,by decide +kernel⟩
theorem newDrift21 : drift 88021 28892 2091702233 320000 5 1 25 12800 = 227579377225818485423576167392000 := peak850_88021_12800.calcDrift (by decide) (by decide) (by decide +kernel)
def b21 : Uniform.Book := ⟨PeakGrid.plan21,x88021_64486,4817,2091702233,1,900,1008,827,0,730,227579377225818485423576167392000,443663901883923216,265789568381537873968306560⟩
theorem c21 : b21.Checked := ⟨valid88021_64486,PeakGrid.audit21,newDrift21,tail88021,by decide +kernel⟩
theorem newDrift22 : drift 88021 28892 2091702233 307200 5 1 29 10594 = 198311583745271537403656543228256 := peak850_88021_10593.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b22 : Uniform.Book := ⟨PeakGrid.plan22,x88021_64486,4817,2091702233,1,900,1008,827,0,730,198311583745271537403656543228256,443663901883923216,230463604343757375726723072⟩
theorem c22 : b22.Checked := ⟨valid88021_64486,PeakGrid.audit22,newDrift22,tail88021,by decide +kernel⟩
theorem newDrift23 : drift 88021 28892 2091702233 309600 5 1 33 9382 = 186352433097771985535764398917916 := peak850_88021_9381.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b23 : Uniform.Book := ⟨PeakGrid.plan23,x88021_64486,4817,2091702233,1,900,1008,827,0,730,186352433097771985535764398917916,443663901883923216,267192403405490282259545600⟩
theorem c23 : b23.Checked := ⟨valid88021_64486,PeakGrid.audit23,newDrift23,tail88021,by decide +kernel⟩
theorem newDrift24 : drift 88021 28892 2091702233 312800 5 1 37 8455 = 176528086413882585470115458154300 := peak850_88021_8454.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b24 : Uniform.Book := ⟨PeakGrid.plan24,x88021_64486,4817,2091702233,1,900,1008,827,0,730,176528086413882585470115458154300,443663901883923216,288625444670311857932006400⟩
theorem c24 : b24.Checked := ⟨valid88021_64486,PeakGrid.audit24,newDrift24,tail88021,by decide +kernel⟩
theorem newDrift25 : drift 88021 28892 2091702233 316000 5 1 41 7708 = 167883637859456545221681462218304 := peak850_88021_7707.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b25 : Uniform.Book := ⟨PeakGrid.plan25,x88021_64486,4817,2091702233,1,900,1008,827,0,730,167883637859456545221681462218304,443663901883923216,303429595710729242856908800⟩
theorem c25 : b25.Checked := ⟨valid88021_64486,PeakGrid.audit25,newDrift25,tail88021,by decide +kernel⟩
theorem newDrift26 : drift 88021 28892 2091702233 336600 5 1 45 7480 = 175261283875641723404250533433660 := peak850_88021_7480.calcDrift (by decide) (by decide) (by decide +kernel)
def b26 : Uniform.Book := ⟨PeakGrid.plan26,x88021_64486,4817,2091702233,1,900,1008,827,0,730,175261283875641723404250533433660,443663901883923216,320163626977670484923622400⟩
theorem c26 : b26.Checked := ⟨valid88021_64486,PeakGrid.audit26,newDrift26,tail88021,by decide +kernel⟩
theorem newDrift27 : drift 88021 28892 2091702233 363000 5 1 49 7409 = 187772557264279779517110970155336 := peak850_88021_7408.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b27 : Uniform.Book := ⟨PeakGrid.plan27,x88021_64486,4817,2091702233,1,900,1008,827,0,730,187772557264279779517110970155336,443663901883923216,339396334061718196480896000⟩
theorem c27 : b27.Checked := ⟨valid88021_64486,PeakGrid.audit27,newDrift27,tail88021,by decide +kernel⟩
theorem newDrift28 : drift 88021 28892 2091702233 372480 5 1 53 7028 = 185810035931900381980087185108948 := peak850_88021_7027.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b28 : Uniform.Book := ⟨PeakGrid.plan28,x88021_64486,4817,2091702233,1,900,1008,827,0,730,185810035931900381980087185108948,443663901883923216,367234524753333030982630400⟩
theorem c28 : b28.Checked := ⟨valid88021_64486,PeakGrid.audit28,newDrift28,tail88021,by decide +kernel⟩
theorem newDrift29 : drift 88021 28892 2091702233 376320 5 1 57 6603 = 179626083923710550010489624085140 := peak850_88021_6602.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b29 : Uniform.Book := ⟨PeakGrid.plan29,x88021_64486,4817,2091702233,1,900,1008,827,0,730,179626083923710550010489624085140,443663901883923216,439874602345563945535315200⟩
theorem c29 : b29.Checked := ⟨valid88021_64486,PeakGrid.audit29,newDrift29,tail88021,by decide +kernel⟩
theorem newDrift30 : drift 88021 28892 2091702233 382800 5 1 61 6276 = 176149774275149713250362338271452 := peak850_88021_6275.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b30 : Uniform.Book := ⟨PeakGrid.plan30,x88021_64486,4817,2091702233,1,900,1008,827,0,730,176149774275149713250362338271452,443663901883923216,448811459654562510640332800⟩
theorem c30 : b30.Checked := ⟨valid88021_64486,PeakGrid.audit30,newDrift30,tail88021,by decide +kernel⟩
theorem newDrift31 : drift 88021 28892 2091702233 397200 5 1 65 6111 = 179254082611803794951057963061840 := peak850_88021_6110.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b31 : Uniform.Book := ⟨PeakGrid.plan31,x88021_64486,4817,2091702233,1,900,1008,827,0,730,179254082611803794951057963061840,443663901883923216,453297576681629527745452800⟩
theorem c31 : b31.Checked := ⟨valid88021_64486,PeakGrid.audit31,newDrift31,tail88021,by decide +kernel⟩
theorem newDrift32 : drift 88021 28892 2091702233 404400 5 1 67 6036 = 180851130357622693550143523323836 := peak850_88021_6035.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b32 : Uniform.Book := ⟨PeakGrid.plan32,x88021_64486,4817,2091702233,1,900,1008,827,0,730,180851130357622693550143523323836,443663901883923216,461017125073157080692275200⟩
theorem c32 : b32.Checked := ⟨valid88021_64486,PeakGrid.audit32,newDrift32,tail88021,by decide +kernel⟩
theorem newDrift33 : drift 88021 28892 2091702233 411600 5 1 69 5966 = 182475148222974671739983452368744 := peak850_88021_5965.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b33 : Uniform.Book := ⟨PeakGrid.plan33,x88021_64486,4817,2091702233,1,900,1008,827,0,730,182475148222974671739983452368744,443663901883923216,476832173362777643669753600⟩
theorem c33 : b33.Checked := ⟨valid88021_64486,PeakGrid.audit33,newDrift33,tail88021,by decide +kernel⟩
theorem newDrift34 : drift 88021 28892 2091702233 418800 5 1 71 5899 = 184124180448356301233922477680268 := peak850_88021_5898.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b34 : Uniform.Book := ⟨PeakGrid.plan34,x88021_64486,4817,2091702233,1,900,1008,827,0,730,184124180448356301233922477680268,443663901883923216,478794177726835148027696000⟩
theorem c34 : b34.Checked := ⟨valid88021_64486,PeakGrid.audit34,newDrift34,tail88021,by decide +kernel⟩
theorem newDrift35 : drift 88021 28892 2091702233 440000 5 1 72 6112 = 198577646227662332575351001846400 := part850_88021_6111.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b35 : Uniform.Book := ⟨PeakGrid.plan35,x88021_64486,4817,2091702233,1,900,1008,827,0,730,198577646227662332575351001846400,443663901883923216,619929593317492762196121600⟩
theorem c35 : b35.Checked := ⟨valid88021_64486,PeakGrid.audit35,newDrift35,tail88021,by decide +kernel⟩
theorem newDrift36 : drift 88021 28892 2091702233 424984 5 1 73 5822 = 185022844089236488185889804074624 := peak850_88021_5821.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b36 : Uniform.Book := ⟨PeakGrid.plan36,x88021_64486,4817,2091702233,1,900,1008,827,0,730,185022844089236488185889804074624,443663901883923216,493491493391846625483785600⟩
theorem c36 : b36.Checked := ⟨valid88021_64486,PeakGrid.audit36,newDrift36,tail88021,by decide +kernel⟩
theorem newDrift37 : drift 88021 28892 2091702233 427570 5 1 74 5778 = 185101051113346597903233736025424 := peak850_88021_5777.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b37 : Uniform.Book := ⟨PeakGrid.plan37,x88021_64486,4817,2091702233,1,900,1008,827,0,730,185101051113346597903233736025424,443663901883923216,500656477840344932193561600⟩
theorem c37 : b37.Checked := ⟨valid88021_64486,PeakGrid.audit37,newDrift37,tail88021,by decide +kernel⟩
theorem newDrift38 : drift 88021 28892 2091702233 448077 5 1 75 5975 = 198872209699447848961658905861812 := part850_88021_5974.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b38 : Uniform.Book := ⟨PeakGrid.plan38,x88021_64486,4817,2091702233,1,900,1008,827,0,730,198872209699447848961658905861812,443663901883923216,634290619617252439688156800⟩
theorem c38 : b38.Checked := ⟨valid88021_64486,PeakGrid.audit38,newDrift38,tail88021,by decide +kernel⟩
theorem newDrift39 : drift 88021 28892 2091702233 450769 5 1 76 5932 = 198992734391309937876838092587844 := part850_88021_5931.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b39 : Uniform.Book := ⟨PeakGrid.plan39,x88021_64486,4817,2091702233,1,900,1008,827,0,730,198992734391309937876838092587844,443663901883923216,642395537429310273679728000⟩
theorem c39 : b39.Checked := ⟨valid88021_64486,PeakGrid.audit39,newDrift39,tail88021,by decide +kernel⟩
theorem newDrift40 : drift 88021 28892 2091702233 453462 5 1 77 5890 = 199124735224572517723788505388016 := part850_88021_5889.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b40 : Uniform.Book := ⟨PeakGrid.plan40,x88021_64486,4817,2091702233,1,900,1008,827,0,730,199124735224572517723788505388016,443663901883923216,650266409133674623487052800⟩
theorem c40 : b40.Checked := ⟨valid88021_64486,PeakGrid.audit40,newDrift40,tail88021,by decide +kernel⟩
theorem newDrift41 : drift 88021 28892 2091702233 456154 5 1 78 5849 = 199266344235763938495704337848088 := part850_88021_5848.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b41 : Uniform.Book := ⟨PeakGrid.plan41,x88021_64486,4817,2091702233,1,900,1008,827,0,730,199266344235763938495704337848088,443663901883923216,658215397694746812780339200⟩
theorem c41 : b41.Checked := ⟨valid88021_64486,PeakGrid.audit41,newDrift41,tail88021,by decide +kernel⟩
theorem newDrift42 : drift 88021 28892 2091702233 458846 5 1 79 5809 = 199418011626488048360287602916536 := part850_88021_5808.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b42 : Uniform.Book := ⟨PeakGrid.plan42,x88021_64486,4817,2091702233,1,900,1008,827,0,730,199418011626488048360287602916536,443663901883923216,666332533549378250819622400⟩
theorem c42 : b42.Checked := ⟨valid88021_64486,PeakGrid.audit42,newDrift42,tail88021,by decide +kernel⟩
theorem newDrift43 : drift 88021 28892 2091702233 461538 5 1 80 5770 = 199579430689749892497899527910448 := part850_88021_5769.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b43 : Uniform.Book := ⟨PeakGrid.plan43,x88021_64486,4817,2091702233,1,900,1008,827,0,730,199579430689749892497899527910448,443663901883923216,674415028464624621834508800⟩
theorem c43 : b43.Checked := ⟨valid88021_64486,PeakGrid.audit43,newDrift43,tail88021,by decide +kernel⟩
theorem newDrift44 : drift 88021 28892 2091702233 445662 5 1 81 5502 = 185929949114828910685073223801216 := peak850_88021_5502.calcDrift (by decide) (by decide) (by decide +kernel)
def b44 : Uniform.Book := ⟨PeakGrid.plan44,x88021_64486,4817,2091702233,1,900,1008,827,0,980,185929949114828910685073223801216,443663901883923216,430637164201125404535600000⟩
theorem c44 : b44.Checked := ⟨valid88021_64486,PeakGrid.audit44,newDrift44,tail88021,by decide +kernel⟩
theorem newDrift45 : drift 88021 28892 2091702233 493000 5 1 91 5418 = 203266581256614409825431929722620 := part850_88021_5417.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b45 : Uniform.Book := ⟨PeakGrid.plan45,x88021_64486,4817,2091702233,1,900,1008,827,0,980,203266581256614409825431929722620,443663901883923216,633405157192155299789241600⟩
theorem c45 : b45.Checked := ⟨valid88021_64486,PeakGrid.audit45,newDrift45,tail88021,by decide +kernel⟩
theorem col0_0 : PeakColumn7116 1008 1165 827 0 730 980 1 900 :=
  ⟨(Wide.Catalog.Row.extend 8 (Wide.Catalog.Row.extend 4 (Wide.Catalog.Row.extend 2 (Wide.Catalog.Row.extend 1 (Wide.Catalog.Row.single c0) (Wide.Catalog.Row.single c1)) (Wide.Catalog.Row.extend 3 (Wide.Catalog.Row.single c2) (Wide.Catalog.Row.single c3))) (Wide.Catalog.Row.extend 6 (Wide.Catalog.Row.extend 5 (Wide.Catalog.Row.single c4) (Wide.Catalog.Row.single c5)) (Wide.Catalog.Row.extend 7 (Wide.Catalog.Row.single c6) (Wide.Catalog.Row.single c7)))) (Wide.Catalog.Row.extend 12 (Wide.Catalog.Row.extend 10 (Wide.Catalog.Row.extend 9 (Wide.Catalog.Row.single c8) (Wide.Catalog.Row.single c9)) (Wide.Catalog.Row.extend 11 (Wide.Catalog.Row.single c10) (Wide.Catalog.Row.single c11))) (Wide.Catalog.Row.extend 14 (Wide.Catalog.Row.extend 13 (Wide.Catalog.Row.single c12) (Wide.Catalog.Row.single c13)) (Wide.Catalog.Row.extend 15 (Wide.Catalog.Row.single c14) (Wide.Catalog.Row.single c15))))),
   (Uniform.Catalog.Row.extend 60 (Uniform.Catalog.Row.extend 32 (Uniform.Catalog.Row.extend 20 (Uniform.Catalog.Row.extend 17 (Uniform.Catalog.Row.single c16) (Uniform.Catalog.Row.extend 18 (Uniform.Catalog.Row.single c17) (Uniform.Catalog.Row.single c18))) (Uniform.Catalog.Row.extend 24 (Uniform.Catalog.Row.extend 22 (Uniform.Catalog.Row.single c19) (Uniform.Catalog.Row.single c20)) (Uniform.Catalog.Row.extend 28 (Uniform.Catalog.Row.single c21) (Uniform.Catalog.Row.single c22)))) (Uniform.Catalog.Row.extend 44 (Uniform.Catalog.Row.extend 36 (Uniform.Catalog.Row.single c23) (Uniform.Catalog.Row.extend 40 (Uniform.Catalog.Row.single c24) (Uniform.Catalog.Row.single c25))) (Uniform.Catalog.Row.extend 52 (Uniform.Catalog.Row.extend 48 (Uniform.Catalog.Row.single c26) (Uniform.Catalog.Row.single c27)) (Uniform.Catalog.Row.extend 56 (Uniform.Catalog.Row.single c28) (Uniform.Catalog.Row.single c29))))) (Uniform.Catalog.Row.extend 73 (Uniform.Catalog.Row.extend 68 (Uniform.Catalog.Row.extend 64 (Uniform.Catalog.Row.single c30) (Uniform.Catalog.Row.extend 66 (Uniform.Catalog.Row.single c31) (Uniform.Catalog.Row.single c32))) (Uniform.Catalog.Row.extend 71 (Uniform.Catalog.Row.extend 70 (Uniform.Catalog.Row.single c33) (Uniform.Catalog.Row.single c34)) (Uniform.Catalog.Row.extend 72 (Uniform.Catalog.Row.single c35) (Uniform.Catalog.Row.single c36)))) (Uniform.Catalog.Row.extend 76 (Uniform.Catalog.Row.extend 74 (Uniform.Catalog.Row.single c37) (Uniform.Catalog.Row.extend 75 (Uniform.Catalog.Row.single c38) (Uniform.Catalog.Row.single c39))) (Uniform.Catalog.Row.extend 78 (Uniform.Catalog.Row.extend 77 (Uniform.Catalog.Row.single c40) (Uniform.Catalog.Row.single c41)) (Uniform.Catalog.Row.extend 79 (Uniform.Catalog.Row.single c42) (Uniform.Catalog.Row.single c43)))))),
   (Uniform.Catalog.Row.extend 90 (Uniform.Catalog.Row.single c44) (Uniform.Catalog.Row.single c45))⟩
end Iris71.Geo.Radial.Quintic.Catalog.Ridge
end
