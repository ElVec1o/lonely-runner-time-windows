import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K035
noncomputable def t37_1 : List Tri := [⟨1,3,2⟩,⟨1,4,3⟩,⟨1,6,5⟩,⟨1,7,6⟩,⟨1,8,7⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨3,7,4⟩,⟨3,8,5⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨4,8,4⟩,⟨6,7,1⟩,⟨6,8,2⟩,⟨7,8,1⟩,⟨1,8,6⟩,⟨1,7,5⟩,⟨1,6,4⟩,⟨3,8,4⟩,⟨3,7,3⟩,⟨4,8,3⟩,⟨1,8,5⟩,⟨1,4,2⟩,⟨1,7,4⟩,⟨3,6,2⟩,⟨4,7,2⟩,⟨1,6,3⟩,⟨3,8,3⟩,⟨1,8,4⟩,⟨1,3,1⟩,⟨1,7,3⟩,⟨3,7,2⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨1,8,3⟩,⟨1,6,2⟩,⟨3,8,2⟩,⟨1,4,1⟩,⟨1,7,2⟩,⟨3,6,1⟩,⟨4,7,1⟩,⟨1,8,2⟩,⟨3,7,1⟩,⟨4,8,1⟩,⟨1,6,1⟩,⟨3,8,1⟩,⟨1,7,1⟩,⟨1,8,1⟩]
noncomputable def c0 : Cf := ⟨37, 200, 2, 1, 60, t37_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def t38_1 : List Tri := [⟨0,3,3⟩,⟨0,4,4⟩,⟨0,6,6⟩,⟨0,7,7⟩,⟨0,8,8⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨3,7,4⟩,⟨3,8,5⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨4,8,4⟩,⟨6,7,1⟩,⟨6,8,2⟩,⟨7,8,1⟩,⟨0,8,7⟩,⟨0,7,6⟩,⟨0,6,5⟩,⟨3,8,4⟩,⟨0,4,3⟩,⟨0,8,6⟩,⟨3,7,3⟩,⟨4,8,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨3,6,2⟩,⟨4,7,2⟩,⟨0,8,5⟩,⟨3,8,3⟩,⟨0,7,4⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨3,7,2⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨0,7,3⟩,⟨3,8,2⟩,⟨0,8,3⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨3,6,1⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨0,8,2⟩,⟨3,7,1⟩,⟨4,8,1⟩,⟨3,8,1⟩,⟨0,6,1⟩,⟨0,7,1⟩,⟨0,8,1⟩]
noncomputable def c1 : Cf := ⟨38, 200, 2, 1, 420, t38_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def t41_1 : List Tri := [⟨1,2,1⟩,⟨1,4,3⟩,⟨1,6,5⟩,⟨1,7,6⟩,⟨1,8,7⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨2,7,5⟩,⟨2,8,6⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨4,8,4⟩,⟨6,7,1⟩,⟨6,8,2⟩,⟨7,8,1⟩,⟨1,8,6⟩,⟨1,7,5⟩,⟨2,8,5⟩,⟨1,6,4⟩,⟨2,7,4⟩,⟨2,6,3⟩,⟨4,8,3⟩,⟨1,8,5⟩,⟨1,4,2⟩,⟨1,7,4⟩,⟨2,8,4⟩,⟨4,7,2⟩,⟨1,6,3⟩,⟨2,7,3⟩,⟨1,8,4⟩,⟨1,7,3⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨1,8,3⟩,⟨1,6,2⟩,⟨2,7,2⟩,⟨1,4,1⟩,⟨1,7,2⟩,⟨2,8,2⟩,⟨4,7,1⟩,⟨1,8,2⟩,⟨2,6,1⟩,⟨4,8,1⟩,⟨1,6,1⟩,⟨2,7,1⟩,⟨1,7,1⟩,⟨2,8,1⟩,⟨1,8,1⟩]
noncomputable def c2 : Cf := ⟨41, 194, 2, 1, 60, t41_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def t42_1 : List Tri := [⟨0,2,2⟩,⟨0,4,4⟩,⟨0,6,6⟩,⟨0,7,7⟩,⟨0,8,8⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨2,7,5⟩,⟨2,8,6⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨4,8,4⟩,⟨6,7,1⟩,⟨6,8,2⟩,⟨7,8,1⟩,⟨0,8,7⟩,⟨0,7,6⟩,⟨0,6,5⟩,⟨2,8,5⟩,⟨2,7,4⟩,⟨0,4,3⟩,⟨0,8,6⟩,⟨2,6,3⟩,⟨4,8,3⟩,⟨0,7,5⟩,⟨0,6,4⟩,⟨2,8,4⟩,⟨4,7,2⟩,⟨0,8,5⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨0,7,3⟩,⟨2,7,2⟩,⟨0,8,3⟩,⟨0,6,2⟩,⟨2,8,2⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨0,8,2⟩,⟨2,6,1⟩,⟨4,8,1⟩,⟨2,7,1⟩,⟨0,6,1⟩,⟨2,8,1⟩,⟨0,7,1⟩,⟨0,8,1⟩]
noncomputable def c3 : Cf := ⟨42, 194, 2, 1, 420, t42_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def c4 : Cf := ⟨42, 196, 2, 1, 420, t42_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def c5 : Cf := ⟨42, 200, 2, 1, 420, t42_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def c6 : Cf := ⟨42, 208, 2, 1, 420, t42_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, trivial⟩
end J8.Run.K035
