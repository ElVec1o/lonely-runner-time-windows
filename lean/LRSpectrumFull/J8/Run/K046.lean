import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K046
noncomputable def t154_1 : List Tri := [⟨0,2,2⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨0,8,8⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨0,8,7⟩,⟨0,6,5⟩,⟨2,8,5⟩,⟨0,5,4⟩,⟨0,8,6⟩,⟨2,6,3⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨0,2,1⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨6,8,1⟩,⟨0,5,2⟩,⟨0,8,3⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨0,8,2⟩,⟨2,6,1⟩,⟨0,5,1⟩,⟨0,6,1⟩,⟨2,8,1⟩,⟨0,8,1⟩]
noncomputable def c0 : Cf := ⟨154, 48, 2, 1, 420, t154_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def c1 : Cf := ⟨154, 96, 2, 1, 420, t154_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def c2 : Cf := ⟨154, 160, 2, 1, 420, t154_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def t155_1 : List Tri := [⟨2,5,3⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨2,8,5⟩,⟨2,6,3⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨6,8,1⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨2,6,1⟩,⟨2,8,1⟩]
noncomputable def c3 : Cf := ⟨155, 32, 2, 1, 30, t155_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def t157_1 : List Tri := [⟨1,5,4⟩,⟨1,6,5⟩,⟨1,8,7⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨1,8,6⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨1,8,5⟩,⟨5,8,2⟩,⟨1,6,3⟩,⟨1,8,4⟩,⟨1,5,2⟩,⟨6,8,1⟩,⟨1,8,3⟩,⟨1,6,2⟩,⟨5,8,1⟩,⟨1,8,2⟩,⟨1,5,1⟩,⟨1,6,1⟩,⟨1,8,1⟩]
noncomputable def c4 : Cf := ⟨157, 32, 2, 1, 60, t157_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def t158_1 : List Tri := [⟨0,5,5⟩,⟨0,6,6⟩,⟨0,8,8⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨0,8,7⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨0,8,6⟩,⟨0,6,4⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨6,8,1⟩,⟨0,5,2⟩,⟨0,8,3⟩,⟨0,6,2⟩,⟨5,8,1⟩,⟨0,8,2⟩,⟨0,5,1⟩,⟨0,6,1⟩,⟨0,8,1⟩]
noncomputable def c5 : Cf := ⟨158, 32, 2, 1, 420, t158_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def t161_1 : List Tri := [⟨1,2,1⟩,⟨1,3,2⟩,⟨1,4,3⟩,⟨1,6,5⟩,⟨1,8,7⟩,⟨2,3,1⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨3,8,5⟩,⟨4,6,2⟩,⟨4,8,4⟩,⟨6,8,2⟩,⟨1,8,6⟩,⟨2,8,5⟩,⟨1,6,4⟩,⟨3,8,4⟩,⟨2,6,3⟩,⟨4,8,3⟩,⟨1,8,5⟩,⟨1,4,2⟩,⟨2,8,4⟩,⟨3,6,2⟩,⟨1,6,3⟩,⟨3,8,3⟩,⟨1,8,4⟩,⟨1,3,1⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨1,8,3⟩,⟨1,6,2⟩,⟨3,8,2⟩,⟨1,4,1⟩,⟨2,8,2⟩,⟨3,6,1⟩,⟨1,8,2⟩,⟨2,6,1⟩,⟨4,8,1⟩,⟨1,6,1⟩,⟨3,8,1⟩,⟨2,8,1⟩,⟨1,8,1⟩]
noncomputable def c6 : Cf := ⟨161, 14, 2, 1, 60, t161_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def t162_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,4,4⟩,⟨0,6,6⟩,⟨0,8,8⟩,⟨2,3,1⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨3,8,5⟩,⟨4,6,2⟩,⟨4,8,4⟩,⟨6,8,2⟩,⟨0,8,7⟩,⟨0,6,5⟩,⟨2,8,5⟩,⟨3,8,4⟩,⟨0,4,3⟩,⟨0,8,6⟩,⟨2,6,3⟩,⟨4,8,3⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨2,8,4⟩,⟨3,6,2⟩,⟨0,8,5⟩,⟨3,8,3⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨3,8,2⟩,⟨0,8,3⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨2,8,2⟩,⟨3,6,1⟩,⟨0,4,1⟩,⟨0,8,2⟩,⟨2,6,1⟩,⟨4,8,1⟩,⟨3,8,1⟩,⟨0,6,1⟩,⟨2,8,1⟩,⟨0,8,1⟩]
noncomputable def c7 : Cf := ⟨162, 14, 2, 1, 420, t162_1, []⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def c8 : Cf := ⟨162, 28, 2, 1, 420, t162_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def c9 : Cf := ⟨162, 44, 2, 1, 420, t162_1, []⟩
theorem ok9 : CfOk c9 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk9 : checkCf SB SA c9 = true := by decide +kernel
noncomputable def c10 : Cf := ⟨162, 76, 2, 1, 420, t162_1, []⟩
theorem ok10 : CfOk c10 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk10 : checkCf SB SA c10 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, trivial⟩
end J8.Run.K046
