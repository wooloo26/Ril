#![no_main]

use lang_solver::{Atom, Dbm, DualSimplex, FloatConstraint, Place, ProofPred, SatResult, Tnum};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() < 8 {
        return;
    }
    let model: [i128; 4] = [
        i128::from(data[0] as i8),
        i128::from(data[1] as i8),
        i128::from(data[2] as i8),
        i128::from(data[3] as i8),
    ];
    let atoms = [
        Atom::Val(Place::local(0u32)),
        Atom::Val(Place::local(1u32)),
        Atom::Val(Place::local(2u32)),
        Atom::Val(Place::local(3u32)),
    ];

    let mut dbm: Dbm<u32> = Dbm::new();
    let mut sx = DualSimplex::new(4);

    for chunk in data[4..].chunks_exact(4).take(48) {
        let op = chunk[0] % 7;
        let i = usize::from(chunk[1] & 3);
        let j = usize::from(chunk[2] & 3);
        let slack = i128::from(chunk[3] & 15);
        let (ai, aj) = (&atoms[i], &atoms[j]);
        let (vi, vj) = (model[i], model[j]);
        match op {
            0 => dbm.add_le(ai.clone(), aj.clone(), (vi - vj) + slack),
            1 => {
                dbm.add_le(Atom::Zero, ai.clone(), -(vi - slack));
                dbm.add_le(ai.clone(), Atom::Zero, vi + slack);
            }
            2 => {
                let c = i128::from((chunk[3] as i8) % 5);
                if vi - vj != c {
                    dbm.add_ne(ai.clone(), aj.clone(), c);
                }
            }
            3 => {
                let c1 = i128::from(((chunk[3] & 3) as i8) - 1);
                let c2 = i128::from((((chunk[3] >> 2) & 3) as i8) - 1);
                let rhs = c1 * vi + c2 * vj + i128::from((chunk[3] >> 4) & 7);
                dbm.add_lin_le(&[(ai.clone(), c1), (aj.clone(), c2)], rhs);
                sx.add_le(&[(i, c1), (j, c2)], rhs);
            }
            4 => {
                dbm.add_tnum(
                    ai.clone(),
                    Tnum::from_range(Some(vi - slack), Some(vi + slack)),
                );
            }
            5 => {
                dbm.assume(&ProofPred::or(vec![
                    ProofPred::diff_le(Some(ai.clone()), None, vi + slack),
                    ProofPred::diff_le(Some(aj.clone()), None, vj - 1),
                ]));
            }
            _ => {
                let f = Atom::Val(Place::local(10 + (i as u32)));
                dbm.add_float_bound(f, FloatConstraint::Finite, None, false);
            }
        }
    }

    assert!(
        !dbm.unsat,
        "solver falsely reported UNSAT for model {model:?}"
    );
    assert_ne!(sx.check_sat(), SatResult::Unsat);
    for (i, a) in atoms.iter().enumerate() {
        let v = model[i];
        if let Some(lb) = dbm.lb(a) {
            assert!(v >= lb, "unsound lb {lb} > {v}");
        }
        if let Some(ub) = dbm.ub(a) {
            assert!(v <= ub, "unsound ub {ub} < {v}");
        }
    }
});
