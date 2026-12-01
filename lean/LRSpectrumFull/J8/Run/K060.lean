import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K060
noncomputable def t342_1 : List Tri := [⟨0,3,3⟩,⟨0,5,5⟩,⟨0,7,7⟩,⟨3,5,2⟩,⟨3,7,4⟩,⟨5,7,2⟩,⟨0,7,6⟩,⟨0,5,4⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨0,5,3⟩,⟨0,7,4⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨0,3,1⟩,⟨0,7,2⟩,⟨3,7,1⟩,⟨0,5,1⟩,⟨0,7,1⟩]
noncomputable def c0 : Cf := ⟨342, 64, 2, 1, 60, t342_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def c1 : Cf := ⟨342, 128, 2, 1, 60, t342_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def t343_1 : List Tri := [⟨3,5,2⟩,⟨3,7,4⟩,⟨5,7,2⟩,⟨3,7,3⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨3,7,1⟩]
noncomputable def c2 : Cf := ⟨343, 0, 2, 1, 6, t343_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def t345_1 : List Tri := [⟨1,2,1⟩,⟨1,5,4⟩,⟨1,7,6⟩,⟨2,5,3⟩,⟨2,7,5⟩,⟨5,7,2⟩,⟨1,7,5⟩,⟨2,7,4⟩,⟨1,5,3⟩,⟨1,7,4⟩,⟨2,5,2⟩,⟨2,7,3⟩,⟨1,5,2⟩,⟨1,7,3⟩,⟨5,7,1⟩,⟨2,7,2⟩,⟨1,7,2⟩,⟨2,5,1⟩,⟨1,5,1⟩,⟨2,7,1⟩,⟨1,7,1⟩]
noncomputable def c3 : Cf := ⟨345, 2, 2, 1, 60, t345_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def t346_1 : List Tri := [⟨0,2,2⟩,⟨0,5,5⟩,⟨0,7,7⟩,⟨2,5,3⟩,⟨2,7,5⟩,⟨5,7,2⟩,⟨0,7,6⟩,⟨0,5,4⟩,⟨2,7,4⟩,⟨0,7,5⟩,⟨2,5,2⟩,⟨0,5,3⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨2,7,2⟩,⟨2,5,1⟩,⟨0,7,2⟩,⟨0,5,1⟩,⟨2,7,1⟩,⟨0,7,1⟩]
noncomputable def c4 : Cf := ⟨346, 2, 2, 1, 60, t346_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def c5 : Cf := ⟨346, 4, 2, 1, 60, t346_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def c6 : Cf := ⟨346, 8, 2, 1, 60, t346_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def c7 : Cf := ⟨346, 16, 2, 1, 60, t346_1, []⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def c8 : Cf := ⟨346, 32, 2, 1, 60, t346_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def c9 : Cf := ⟨346, 64, 2, 1, 60, t346_1, []⟩
theorem ok9 : CfOk c9 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk9 : checkCf SB SA c9 = true := by decide +kernel
noncomputable def c10 : Cf := ⟨346, 128, 2, 1, 60, t346_1, []⟩
theorem ok10 : CfOk c10 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk10 : checkCf SB SA c10 = true := by decide +kernel
noncomputable def t347_1 : List Tri := [⟨2,5,3⟩,⟨2,7,5⟩,⟨5,7,2⟩,⟨2,7,4⟩,⟨2,5,2⟩,⟨2,7,3⟩,⟨5,7,1⟩,⟨2,7,2⟩,⟨2,5,1⟩,⟨2,7,1⟩]
noncomputable def c11 : Cf := ⟨347, 0, 2, 1, 12, t347_1, []⟩
theorem ok11 : CfOk c11 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk11 : checkCf SB SA c11 = true := by decide +kernel
noncomputable def t349_1 : List Tri := [⟨1,5,4⟩,⟨1,7,6⟩,⟨5,7,2⟩,⟨1,7,5⟩,⟨1,5,3⟩,⟨1,7,4⟩,⟨1,5,2⟩,⟨1,7,3⟩,⟨5,7,1⟩,⟨1,7,2⟩,⟨1,5,1⟩,⟨1,7,1⟩]
noncomputable def c12 : Cf := ⟨349, 0, 2, 1, 30, t349_1, []⟩
theorem ok12 : CfOk c12 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk12 : checkCf SB SA c12 = true := by decide +kernel
noncomputable def t350_1 : List Tri := [⟨0,5,5⟩,⟨0,7,7⟩,⟨5,7,2⟩,⟨0,7,6⟩,⟨0,5,4⟩,⟨0,7,5⟩,⟨0,5,3⟩,⟨0,7,4⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨0,7,2⟩,⟨0,5,1⟩,⟨0,7,1⟩]
noncomputable def c13 : Cf := ⟨350, 0, 2, 1, 60, t350_1, [[8798239457616,8798239457648],[8798239457616,8798240506224],[8798239457616,8798241554800],[8798240506192,8798239457648],[8798240506192,8798240506224],[8798240506192,8798241554800],[8798241554768,8798239457648],[8798241554768,8798240506224],[8798241554768,8798241554800]]⟩
theorem ok13 : CfOk c13 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk13 : checkCf SB SA c13 = true := by decide +kernel
noncomputable def t354_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,4,4⟩,⟨0,7,7⟩,⟨2,3,1⟩,⟨2,4,2⟩,⟨2,7,5⟩,⟨3,4,1⟩,⟨3,7,4⟩,⟨4,7,3⟩,⟨0,7,6⟩,⟨2,7,4⟩,⟨0,4,3⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨4,7,2⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨2,4,1⟩,⟨3,7,2⟩,⟨0,7,3⟩,⟨2,7,2⟩,⟨0,3,1⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨3,7,1⟩,⟨2,7,1⟩,⟨0,7,1⟩]
noncomputable def c14 : Cf := ⟨354, 12, 2, 1, 60, t354_1, []⟩
theorem ok14 : CfOk c14 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk14 : checkCf SB SA c14 = true := by decide +kernel
noncomputable def t357_1 : List Tri := [⟨1,3,2⟩,⟨1,4,3⟩,⟨1,7,6⟩,⟨3,4,1⟩,⟨3,7,4⟩,⟨4,7,3⟩,⟨1,7,5⟩,⟨3,7,3⟩,⟨1,4,2⟩,⟨1,7,4⟩,⟨4,7,2⟩,⟨1,3,1⟩,⟨1,7,3⟩,⟨3,7,2⟩,⟨1,4,1⟩,⟨1,7,2⟩,⟨4,7,1⟩,⟨3,7,1⟩,⟨1,7,1⟩]
noncomputable def c15 : Cf := ⟨357, 8, 2, 1, 30, t357_1, []⟩
theorem ok15 : CfOk c15 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk15 : checkCf SB SA c15 = true := by decide +kernel
noncomputable def t358_1 : List Tri := [⟨0,3,3⟩,⟨0,4,4⟩,⟨0,7,7⟩,⟨3,4,1⟩,⟨3,7,4⟩,⟨4,7,3⟩,⟨0,7,6⟩,⟨0,4,3⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨4,7,2⟩,⟨0,7,4⟩,⟨0,4,2⟩,⟨3,7,2⟩,⟨0,7,3⟩,⟨0,3,1⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨3,7,1⟩,⟨0,7,1⟩]
noncomputable def c16 : Cf := ⟨358, 8, 2, 1, 60, t358_1, []⟩
theorem ok16 : CfOk c16 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk16 : checkCf SB SA c16 = true := by decide +kernel
noncomputable def t361_1 : List Tri := [⟨1,2,1⟩,⟨1,4,3⟩,⟨1,7,6⟩,⟨2,4,2⟩,⟨2,7,5⟩,⟨4,7,3⟩,⟨1,7,5⟩,⟨2,7,4⟩,⟨1,4,2⟩,⟨1,7,4⟩,⟨4,7,2⟩,⟨2,7,3⟩,⟨1,7,3⟩,⟨2,4,1⟩,⟨2,7,2⟩,⟨1,4,1⟩,⟨1,7,2⟩,⟨4,7,1⟩,⟨2,7,1⟩,⟨1,7,1⟩]
noncomputable def c17 : Cf := ⟨361, 2, 2, 1, 60, t361_1, []⟩
theorem ok17 : CfOk c17 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk17 : checkCf SB SA c17 = true := by decide +kernel
noncomputable def t362_1 : List Tri := [⟨0,2,2⟩,⟨0,4,4⟩,⟨0,7,7⟩,⟨2,4,2⟩,⟨2,7,5⟩,⟨4,7,3⟩,⟨0,7,6⟩,⟨2,7,4⟩,⟨0,4,3⟩,⟨0,7,5⟩,⟨4,7,2⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨2,4,1⟩,⟨0,7,3⟩,⟨2,7,2⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨2,7,1⟩,⟨0,7,1⟩]
noncomputable def c18 : Cf := ⟨362, 2, 2, 1, 60, t362_1, []⟩
theorem ok18 : CfOk c18 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk18 : checkCf SB SA c18 = true := by decide +kernel
noncomputable def c19 : Cf := ⟨362, 4, 2, 1, 60, t362_1, []⟩
theorem ok19 : CfOk c19 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk19 : checkCf SB SA c19 = true := by decide +kernel
noncomputable def c20 : Cf := ⟨362, 8, 2, 1, 60, t362_1, []⟩
theorem ok20 : CfOk c20 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk20 : checkCf SB SA c20 = true := by decide +kernel
noncomputable def c21 : Cf := ⟨362, 16, 2, 1, 60, t362_1, []⟩
theorem ok21 : CfOk c21 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk21 : checkCf SB SA c21 = true := by decide +kernel
noncomputable def c22 : Cf := ⟨362, 32, 2, 1, 60, t362_1, []⟩
theorem ok22 : CfOk c22 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk22 : checkCf SB SA c22 = true := by decide +kernel
noncomputable def c23 : Cf := ⟨362, 64, 2, 1, 60, t362_1, []⟩
theorem ok23 : CfOk c23 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk23 : checkCf SB SA c23 = true := by decide +kernel
noncomputable def c24 : Cf := ⟨362, 128, 2, 1, 60, t362_1, []⟩
theorem ok24 : CfOk c24 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk24 : checkCf SB SA c24 = true := by decide +kernel
noncomputable def t363_1 : List Tri := [⟨2,4,2⟩,⟨2,7,5⟩,⟨4,7,3⟩,⟨2,7,4⟩,⟨4,7,2⟩,⟨2,7,3⟩,⟨2,4,1⟩,⟨2,7,2⟩,⟨4,7,1⟩,⟨2,7,1⟩]
noncomputable def c25 : Cf := ⟨363, 0, 2, 1, 12, t363_1, []⟩
theorem ok25 : CfOk c25 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk25 : checkCf SB SA c25 = true := by decide +kernel
noncomputable def t365_1 : List Tri := [⟨1,4,3⟩,⟨1,7,6⟩,⟨4,7,3⟩,⟨1,7,5⟩,⟨1,4,2⟩,⟨1,7,4⟩,⟨4,7,2⟩,⟨1,7,3⟩,⟨1,4,1⟩,⟨1,7,2⟩,⟨4,7,1⟩,⟨1,7,1⟩]
noncomputable def c26 : Cf := ⟨365, 0, 2, 1, 10, t365_1, []⟩
theorem ok26 : CfOk c26 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk26 : checkCf SB SA c26 = true := by decide +kernel
noncomputable def t366_1 : List Tri := [⟨0,4,4⟩,⟨0,7,7⟩,⟨4,7,3⟩,⟨0,7,6⟩,⟨0,4,3⟩,⟨0,7,5⟩,⟨4,7,2⟩,⟨0,7,4⟩,⟨0,4,2⟩,⟨0,7,3⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨0,7,1⟩]
noncomputable def c27 : Cf := ⟨366, 0, 2, 1, 60, t366_1, [[8798239457600,8798239457648],[8798239457600,8798240506224],[8798239457600,8798241554800],[8798240506176,8798239457648],[8798240506176,8798240506224],[8798240506176,8798241554800],[8798241554752,8798239457648],[8798241554752,8798240506224],[8798241554752,8798241554800]]⟩
theorem ok27 : CfOk c27 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk27 : checkCf SB SA c27 = true := by decide +kernel
noncomputable def t370_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,7,7⟩,⟨2,3,1⟩,⟨2,7,5⟩,⟨3,7,4⟩,⟨0,7,6⟩,⟨2,7,4⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨3,7,2⟩,⟨0,7,3⟩,⟨2,7,2⟩,⟨0,3,1⟩,⟨0,7,2⟩,⟨3,7,1⟩,⟨2,7,1⟩,⟨0,7,1⟩]
noncomputable def c28 : Cf := ⟨370, 4, 2, 1, 60, t370_1, [[8793945538931,8802535473522],[8802535473523,8793945538930]]⟩
theorem ok28 : CfOk c28 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk28 : checkCf SB SA c28 = true := by decide +kernel
noncomputable def t373_1 : List Tri := [⟨1,3,2⟩,⟨1,7,6⟩,⟨3,7,4⟩,⟨1,7,5⟩,⟨3,7,3⟩,⟨1,7,4⟩,⟨1,3,1⟩,⟨1,7,3⟩,⟨3,7,2⟩,⟨1,7,2⟩,⟨3,7,1⟩,⟨1,7,1⟩]
noncomputable def c29 : Cf := ⟨373, 0, 2, 1, 30, t373_1, [[8793945538931,8802535473521],[8802535473523,8793945538929]]⟩
theorem ok29 : CfOk c29 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk29 : checkCf SB SA c29 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13, chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22, chk23, chk24, chk25, chk26, chk27, chk28, chk29, trivial⟩
end J8.Run.K060
