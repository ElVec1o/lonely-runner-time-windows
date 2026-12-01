import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K029
noncomputable def t381_1 : List Tri := [⟨1,7,6⟩,⟨1,7,5⟩,⟨1,7,4⟩,⟨1,7,3⟩,⟨1,7,2⟩,⟨1,7,1⟩]
noncomputable def c0 : Cf := ⟨381, 0, 1, 1, 10, t381_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inr ⟨rfl, 6, by decide +kernel⟩⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def t382_1 : List Tri := [⟨0,7,7⟩,⟨0,7,6⟩,⟨0,7,5⟩,⟨0,7,4⟩,⟨0,7,3⟩,⟨0,7,2⟩,⟨0,7,1⟩]
noncomputable def c1 : Cf := ⟨382, 0, 1, 1, 60, t382_1, [[8798239457648],[8798240506224],[8798241554800]]⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inr ⟨rfl, 6, by decide +kernel⟩⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def t386_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,4,4⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨2,3,1⟩,⟨2,4,2⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨3,4,1⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨5,6,1⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨0,4,3⟩,⟨2,6,3⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨3,6,2⟩,⟨0,5,3⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨3,5,1⟩,⟨4,6,1⟩,⟨0,5,2⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨3,6,1⟩,⟨0,4,1⟩,⟨2,6,1⟩,⟨0,5,1⟩,⟨0,6,1⟩]
noncomputable def c2 : Cf := ⟨386, 60, 1, 1, 60, t386_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inr ⟨rfl, 38, by decide +kernel⟩⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def t389_1 : List Tri := [⟨1,3,2⟩,⟨1,4,3⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨3,4,1⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨5,6,1⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨1,4,2⟩,⟨3,6,2⟩,⟨1,6,3⟩,⟨1,3,1⟩,⟨1,5,2⟩,⟨3,5,1⟩,⟨4,6,1⟩,⟨1,6,2⟩,⟨1,4,1⟩,⟨3,6,1⟩,⟨1,5,1⟩,⟨1,6,1⟩]
noncomputable def c3 : Cf := ⟨389, 56, 1, 1, 12, t389_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inr ⟨rfl, 23, by decide +kernel⟩⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def t390_1 : List Tri := [⟨0,3,3⟩,⟨0,4,4⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨3,4,1⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨5,6,1⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨0,4,3⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨3,6,2⟩,⟨0,5,3⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨3,5,1⟩,⟨4,6,1⟩,⟨0,5,2⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨3,6,1⟩,⟨0,4,1⟩,⟨0,5,1⟩,⟨0,6,1⟩]
noncomputable def c4 : Cf := ⟨390, 56, 1, 1, 60, t390_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inr ⟨rfl, 26, by decide +kernel⟩⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def t393_1 : List Tri := [⟨1,2,1⟩,⟨1,4,3⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨2,4,2⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨5,6,1⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨2,6,3⟩,⟨1,4,2⟩,⟨2,5,2⟩,⟨1,6,3⟩,⟨1,5,2⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨4,6,1⟩,⟨1,6,2⟩,⟨1,4,1⟩,⟨2,5,1⟩,⟨1,5,1⟩,⟨2,6,1⟩,⟨1,6,1⟩]
noncomputable def c5 : Cf := ⟨393, 50, 1, 1, 12, t393_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inr ⟨rfl, 25, by decide +kernel⟩⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def t394_1 : List Tri := [⟨0,2,2⟩,⟨0,4,4⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨2,4,2⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨5,6,1⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨0,4,3⟩,⟨2,6,3⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨0,5,3⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨4,6,1⟩,⟨0,5,2⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨0,4,1⟩,⟨2,6,1⟩,⟨0,5,1⟩,⟨0,6,1⟩]
noncomputable def c6 : Cf := ⟨394, 50, 1, 1, 60, t394_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inr ⟨rfl, 28, by decide +kernel⟩⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def c7 : Cf := ⟨394, 52, 1, 1, 60, t394_1, []⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inr ⟨rfl, 28, by decide +kernel⟩⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def c8 : Cf := ⟨394, 56, 1, 1, 60, t394_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inr ⟨rfl, 28, by decide +kernel⟩⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def c9 : Cf := ⟨394, 112, 1, 1, 60, t394_1, []⟩
theorem ok9 : CfOk c9 := ⟨by decide +kernel, Or.inr ⟨rfl, 24, by decide +kernel⟩⟩
theorem chk9 : checkCf SB SA c9 = true := by decide +kernel
noncomputable def c10 : Cf := ⟨394, 176, 1, 1, 60, t394_1, []⟩
theorem ok10 : CfOk c10 := ⟨by decide +kernel, Or.inr ⟨rfl, 28, by decide +kernel⟩⟩
theorem chk10 : checkCf SB SA c10 = true := by decide +kernel
noncomputable def t395_1 : List Tri := [⟨2,4,2⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨5,6,1⟩,⟨2,6,3⟩,⟨2,5,2⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨4,6,1⟩,⟨2,5,1⟩,⟨2,6,1⟩]
noncomputable def c11 : Cf := ⟨395, 48, 1, 1, 6, t395_1, []⟩
theorem ok11 : CfOk c11 := ⟨by decide +kernel, Or.inr ⟨rfl, 13, by decide +kernel⟩⟩
theorem chk11 : checkCf SB SA c11 = true := by decide +kernel
noncomputable def t397_1 : List Tri := [⟨1,4,3⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨5,6,1⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨1,4,2⟩,⟨1,6,3⟩,⟨1,5,2⟩,⟨4,6,1⟩,⟨1,6,2⟩,⟨1,4,1⟩,⟨1,5,1⟩,⟨1,6,1⟩]
noncomputable def c12 : Cf := ⟨397, 48, 1, 1, 12, t397_1, []⟩
theorem ok12 : CfOk c12 := ⟨by decide +kernel, Or.inr ⟨rfl, 15, by decide +kernel⟩⟩
theorem chk12 : checkCf SB SA c12 = true := by decide +kernel
noncomputable def t398_1 : List Tri := [⟨0,4,4⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨5,6,1⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨0,4,3⟩,⟨0,6,4⟩,⟨0,5,3⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨4,6,1⟩,⟨0,5,2⟩,⟨0,6,2⟩,⟨0,4,1⟩,⟨0,5,1⟩,⟨0,6,1⟩]
noncomputable def c13 : Cf := ⟨398, 48, 1, 1, 60, t398_1, []⟩
theorem ok13 : CfOk c13 := ⟨by decide +kernel, Or.inr ⟨rfl, 17, by decide +kernel⟩⟩
theorem chk13 : checkCf SB SA c13 = true := by decide +kernel
noncomputable def t401_1 : List Tri := [⟨1,2,1⟩,⟨1,3,2⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨2,3,1⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨5,6,1⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨2,6,3⟩,⟨2,5,2⟩,⟨3,6,2⟩,⟨1,6,3⟩,⟨1,3,1⟩,⟨1,5,2⟩,⟨2,6,2⟩,⟨3,5,1⟩,⟨1,6,2⟩,⟨2,5,1⟩,⟨3,6,1⟩,⟨1,5,1⟩,⟨2,6,1⟩,⟨1,6,1⟩]
noncomputable def c14 : Cf := ⟨401, 38, 1, 1, 12, t401_1, []⟩
theorem ok14 : CfOk c14 := ⟨by decide +kernel, Or.inr ⟨rfl, 25, by decide +kernel⟩⟩
theorem chk14 : checkCf SB SA c14 = true := by decide +kernel
noncomputable def t402_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨2,3,1⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨5,6,1⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨2,6,3⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨3,6,2⟩,⟨0,5,3⟩,⟨0,2,1⟩,⟨0,6,3⟩,⟨2,6,2⟩,⟨3,5,1⟩,⟨0,5,2⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨3,6,1⟩,⟨2,6,1⟩,⟨0,5,1⟩,⟨0,6,1⟩]
noncomputable def c15 : Cf := ⟨402, 38, 1, 1, 60, t402_1, []⟩
theorem ok15 : CfOk c15 := ⟨by decide +kernel, Or.inr ⟨rfl, 28, by decide +kernel⟩⟩
theorem chk15 : checkCf SB SA c15 = true := by decide +kernel
noncomputable def c16 : Cf := ⟨402, 44, 1, 1, 60, t402_1, []⟩
theorem ok16 : CfOk c16 := ⟨by decide +kernel, Or.inr ⟨rfl, 28, by decide +kernel⟩⟩
theorem chk16 : checkCf SB SA c16 = true := by decide +kernel
noncomputable def c17 : Cf := ⟨402, 52, 1, 1, 60, t402_1, []⟩
theorem ok17 : CfOk c17 := ⟨by decide +kernel, Or.inr ⟨rfl, 28, by decide +kernel⟩⟩
theorem chk17 : checkCf SB SA c17 = true := by decide +kernel
noncomputable def c18 : Cf := ⟨402, 100, 1, 1, 60, t402_1, []⟩
theorem ok18 : CfOk c18 := ⟨by decide +kernel, Or.inr ⟨rfl, 27, by decide +kernel⟩⟩
theorem chk18 : checkCf SB SA c18 = true := by decide +kernel
noncomputable def c19 : Cf := ⟨402, 164, 1, 1, 60, t402_1, []⟩
theorem ok19 : CfOk c19 := ⟨by decide +kernel, Or.inr ⟨rfl, 28, by decide +kernel⟩⟩
theorem chk19 : checkCf SB SA c19 = true := by decide +kernel
noncomputable def t403_1 : List Tri := [⟨2,3,1⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨5,6,1⟩,⟨2,6,3⟩,⟨2,5,2⟩,⟨3,6,2⟩,⟨2,6,2⟩,⟨3,5,1⟩,⟨2,5,1⟩,⟨3,6,1⟩,⟨2,6,1⟩]
noncomputable def c20 : Cf := ⟨403, 36, 1, 1, 6, t403_1, []⟩
theorem ok20 : CfOk c20 := ⟨by decide +kernel, Or.inr ⟨rfl, 14, by decide +kernel⟩⟩
theorem chk20 : checkCf SB SA c20 = true := by decide +kernel
noncomputable def t405_1 : List Tri := [⟨1,3,2⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨5,6,1⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨3,6,2⟩,⟨1,6,3⟩,⟨1,3,1⟩,⟨1,5,2⟩,⟨3,5,1⟩,⟨1,6,2⟩,⟨3,6,1⟩,⟨1,5,1⟩,⟨1,6,1⟩]
noncomputable def c21 : Cf := ⟨405, 34, 1, 1, 12, t405_1, []⟩
theorem ok21 : CfOk c21 := ⟨by decide +kernel, Or.inr ⟨rfl, 16, by decide +kernel⟩⟩
theorem chk21 : checkCf SB SA c21 = true := by decide +kernel
noncomputable def c22 : Cf := ⟨405, 36, 1, 1, 12, t405_1, []⟩
theorem ok22 : CfOk c22 := ⟨by decide +kernel, Or.inr ⟨rfl, 16, by decide +kernel⟩⟩
theorem chk22 : checkCf SB SA c22 = true := by decide +kernel
noncomputable def c23 : Cf := ⟨405, 40, 1, 1, 12, t405_1, []⟩
theorem ok23 : CfOk c23 := ⟨by decide +kernel, Or.inr ⟨rfl, 16, by decide +kernel⟩⟩
theorem chk23 : checkCf SB SA c23 = true := by decide +kernel
noncomputable def c24 : Cf := ⟨405, 48, 1, 1, 12, t405_1, []⟩
theorem ok24 : CfOk c24 := ⟨by decide +kernel, Or.inr ⟨rfl, 16, by decide +kernel⟩⟩
theorem chk24 : checkCf SB SA c24 = true := by decide +kernel
noncomputable def c25 : Cf := ⟨405, 96, 1, 1, 12, t405_1, []⟩
theorem ok25 : CfOk c25 := ⟨by decide +kernel, Or.inr ⟨rfl, 15, by decide +kernel⟩⟩
theorem chk25 : checkCf SB SA c25 = true := by decide +kernel
noncomputable def c26 : Cf := ⟨405, 160, 1, 1, 12, t405_1, []⟩
theorem ok26 : CfOk c26 := ⟨by decide +kernel, Or.inr ⟨rfl, 16, by decide +kernel⟩⟩
theorem chk26 : checkCf SB SA c26 = true := by decide +kernel
noncomputable def t406_1 : List Tri := [⟨0,3,3⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨5,6,1⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨3,6,2⟩,⟨0,5,3⟩,⟨0,6,3⟩,⟨3,5,1⟩,⟨0,5,2⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨3,6,1⟩,⟨0,5,1⟩,⟨0,6,1⟩]
noncomputable def c27 : Cf := ⟨406, 34, 1, 1, 60, t406_1, []⟩
theorem ok27 : CfOk c27 := ⟨by decide +kernel, Or.inr ⟨rfl, 18, by decide +kernel⟩⟩
theorem chk27 : checkCf SB SA c27 = true := by decide +kernel
noncomputable def c28 : Cf := ⟨406, 36, 1, 1, 60, t406_1, []⟩
theorem ok28 : CfOk c28 := ⟨by decide +kernel, Or.inr ⟨rfl, 18, by decide +kernel⟩⟩
theorem chk28 : checkCf SB SA c28 = true := by decide +kernel
noncomputable def c29 : Cf := ⟨406, 40, 1, 1, 60, t406_1, []⟩
theorem ok29 : CfOk c29 := ⟨by decide +kernel, Or.inr ⟨rfl, 18, by decide +kernel⟩⟩
theorem chk29 : checkCf SB SA c29 = true := by decide +kernel
noncomputable def c30 : Cf := ⟨406, 48, 1, 1, 60, t406_1, []⟩
theorem ok30 : CfOk c30 := ⟨by decide +kernel, Or.inr ⟨rfl, 18, by decide +kernel⟩⟩
theorem chk30 : checkCf SB SA c30 = true := by decide +kernel
noncomputable def c31 : Cf := ⟨406, 96, 1, 1, 60, t406_1, []⟩
theorem ok31 : CfOk c31 := ⟨by decide +kernel, Or.inr ⟨rfl, 18, by decide +kernel⟩⟩
theorem chk31 : checkCf SB SA c31 = true := by decide +kernel
noncomputable def c32 : Cf := ⟨406, 160, 1, 1, 60, t406_1, []⟩
theorem ok32 : CfOk c32 := ⟨by decide +kernel, Or.inr ⟨rfl, 18, by decide +kernel⟩⟩
theorem chk32 : checkCf SB SA c32 = true := by decide +kernel
noncomputable def t407_1 : List Tri := [⟨3,5,2⟩,⟨3,6,3⟩,⟨5,6,1⟩,⟨3,6,2⟩,⟨3,5,1⟩,⟨3,6,1⟩]
noncomputable def c33 : Cf := ⟨407, 32, 1, 1, 2, t407_1, []⟩
theorem ok33 : CfOk c33 := ⟨by decide +kernel, Or.inr ⟨rfl, 6, by decide +kernel⟩⟩
theorem chk33 : checkCf SB SA c33 = true := by decide +kernel
noncomputable def t409_1 : List Tri := [⟨1,2,1⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨5,6,1⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨2,6,3⟩,⟨2,5,2⟩,⟨1,6,3⟩,⟨1,5,2⟩,⟨2,6,2⟩,⟨1,6,2⟩,⟨2,5,1⟩,⟨1,5,1⟩,⟨2,6,1⟩,⟨1,6,1⟩]
noncomputable def c34 : Cf := ⟨409, 34, 1, 1, 12, t409_1, []⟩
theorem ok34 : CfOk c34 := ⟨by decide +kernel, Or.inr ⟨rfl, 17, by decide +kernel⟩⟩
theorem chk34 : checkCf SB SA c34 = true := by decide +kernel
noncomputable def t410_1 : List Tri := [⟨0,2,2⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨5,6,1⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨2,6,3⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨0,5,3⟩,⟨0,2,1⟩,⟨0,6,3⟩,⟨2,6,2⟩,⟨0,5,2⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨2,6,1⟩,⟨0,5,1⟩,⟨0,6,1⟩]
noncomputable def c35 : Cf := ⟨410, 34, 1, 1, 60, t410_1, []⟩
theorem ok35 : CfOk c35 := ⟨by decide +kernel, Or.inr ⟨rfl, 19, by decide +kernel⟩⟩
theorem chk35 : checkCf SB SA c35 = true := by decide +kernel
noncomputable def c36 : Cf := ⟨410, 36, 1, 1, 60, t410_1, []⟩
theorem ok36 : CfOk c36 := ⟨by decide +kernel, Or.inr ⟨rfl, 19, by decide +kernel⟩⟩
theorem chk36 : checkCf SB SA c36 = true := by decide +kernel
noncomputable def c37 : Cf := ⟨410, 40, 1, 1, 60, t410_1, []⟩
theorem ok37 : CfOk c37 := ⟨by decide +kernel, Or.inr ⟨rfl, 19, by decide +kernel⟩⟩
theorem chk37 : checkCf SB SA c37 = true := by decide +kernel
noncomputable def c38 : Cf := ⟨410, 48, 1, 1, 60, t410_1, []⟩
theorem ok38 : CfOk c38 := ⟨by decide +kernel, Or.inr ⟨rfl, 19, by decide +kernel⟩⟩
theorem chk38 : checkCf SB SA c38 = true := by decide +kernel
noncomputable def c39 : Cf := ⟨410, 96, 1, 1, 60, t410_1, []⟩
theorem ok39 : CfOk c39 := ⟨by decide +kernel, Or.inr ⟨rfl, 18, by decide +kernel⟩⟩
theorem chk39 : checkCf SB SA c39 = true := by decide +kernel
noncomputable def c40 : Cf := ⟨410, 160, 1, 1, 60, t410_1, []⟩
theorem ok40 : CfOk c40 := ⟨by decide +kernel, Or.inr ⟨rfl, 19, by decide +kernel⟩⟩
theorem chk40 : checkCf SB SA c40 = true := by decide +kernel
noncomputable def t411_1 : List Tri := [⟨2,5,3⟩,⟨2,6,4⟩,⟨5,6,1⟩,⟨2,6,3⟩,⟨2,5,2⟩,⟨2,6,2⟩,⟨2,5,1⟩,⟨2,6,1⟩]
noncomputable def c41 : Cf := ⟨411, 32, 1, 1, 6, t411_1, []⟩
theorem ok41 : CfOk c41 := ⟨by decide +kernel, Or.inr ⟨rfl, 8, by decide +kernel⟩⟩
theorem chk41 : checkCf SB SA c41 = true := by decide +kernel
noncomputable def t413_1 : List Tri := [⟨1,5,4⟩,⟨1,6,5⟩,⟨5,6,1⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨1,6,3⟩,⟨1,5,2⟩,⟨1,6,2⟩,⟨1,5,1⟩,⟨1,6,1⟩]
noncomputable def c42 : Cf := ⟨413, 32, 1, 1, 12, t413_1, []⟩
theorem ok42 : CfOk c42 := ⟨by decide +kernel, Or.inr ⟨rfl, 9, by decide +kernel⟩⟩
theorem chk42 : checkCf SB SA c42 = true := by decide +kernel
noncomputable def t414_1 : List Tri := [⟨0,5,5⟩,⟨0,6,6⟩,⟨5,6,1⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨0,6,4⟩,⟨0,5,3⟩,⟨0,6,3⟩,⟨0,5,2⟩,⟨0,6,2⟩,⟨0,5,1⟩,⟨0,6,1⟩]
noncomputable def c43 : Cf := ⟨414, 32, 1, 1, 60, t414_1, []⟩
theorem ok43 : CfOk c43 := ⟨by decide +kernel, Or.inr ⟨rfl, 10, by decide +kernel⟩⟩
theorem chk43 : checkCf SB SA c43 = true := by decide +kernel
noncomputable def t417_1 : List Tri := [⟨1,2,1⟩,⟨1,3,2⟩,⟨1,4,3⟩,⟨1,6,5⟩,⟨2,3,1⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨4,6,2⟩,⟨1,6,4⟩,⟨2,6,3⟩,⟨1,4,2⟩,⟨3,6,2⟩,⟨1,6,3⟩,⟨1,3,1⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨4,6,1⟩,⟨1,6,2⟩,⟨1,4,1⟩,⟨3,6,1⟩,⟨2,6,1⟩,⟨1,6,1⟩]
noncomputable def c44 : Cf := ⟨417, 14, 1, 1, 12, t417_1, []⟩
theorem ok44 : CfOk c44 := ⟨by decide +kernel, Or.inr ⟨rfl, 24, by decide +kernel⟩⟩
theorem chk44 : checkCf SB SA c44 = true := by decide +kernel
noncomputable def t418_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,4,4⟩,⟨0,6,6⟩,⟨2,3,1⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨4,6,2⟩,⟨0,6,5⟩,⟨0,4,3⟩,⟨2,6,3⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨3,6,2⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨4,6,1⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨3,6,1⟩,⟨0,4,1⟩,⟨2,6,1⟩,⟨0,6,1⟩]
noncomputable def c45 : Cf := ⟨418, 14, 1, 1, 30, t418_1, []⟩
theorem ok45 : CfOk c45 := ⟨by decide +kernel, Or.inr ⟨rfl, 27, by decide +kernel⟩⟩
theorem chk45 : checkCf SB SA c45 = true := by decide +kernel
noncomputable def c46 : Cf := ⟨418, 28, 1, 1, 30, t418_1, []⟩
theorem ok46 : CfOk c46 := ⟨by decide +kernel, Or.inr ⟨rfl, 27, by decide +kernel⟩⟩
theorem chk46 : checkCf SB SA c46 = true := by decide +kernel
noncomputable def c47 : Cf := ⟨418, 44, 1, 1, 30, t418_1, []⟩
theorem ok47 : CfOk c47 := ⟨by decide +kernel, Or.inr ⟨rfl, 27, by decide +kernel⟩⟩
theorem chk47 : checkCf SB SA c47 = true := by decide +kernel
noncomputable def c48 : Cf := ⟨418, 76, 1, 1, 30, t418_1, []⟩
theorem ok48 : CfOk c48 := ⟨by decide +kernel, Or.inr ⟨rfl, 27, by decide +kernel⟩⟩
theorem chk48 : checkCf SB SA c48 = true := by decide +kernel
noncomputable def c49 : Cf := ⟨418, 140, 1, 1, 30, t418_1, []⟩
theorem ok49 : CfOk c49 := ⟨by decide +kernel, Or.inr ⟨rfl, 27, by decide +kernel⟩⟩
theorem chk49 : checkCf SB SA c49 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, ok32, ok33, ok34, ok35, ok36, ok37, ok38, ok39, ok40, ok41, ok42, ok43, ok44, ok45, ok46, ok47, ok48, ok49, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13, chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22, chk23, chk24, chk25, chk26, chk27, chk28, chk29, chk30, chk31, chk32, chk33, chk34, chk35, chk36, chk37, chk38, chk39, chk40, chk41, chk42, chk43, chk44, chk45, chk46, chk47, chk48, chk49, trivial⟩
end J8.Run.K029
