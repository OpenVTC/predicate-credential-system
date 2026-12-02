//! A probe of the UOV backend's costs (feature `uov`): runs one identifier proof check several
//! times with the phase timings of `voleith` (`VOLEITH_TRACE=1`).
//!
//! ```text
//! VOLEITH_TRACE=1 cargo run --release --features uov --example uov_probe
//! ```
use std::time::Instant;

use predicate_credential_system::pcreds::{
    Policy, Protocol,
    uov::{Small, UovBackend},
};
use rand::{SeedableRng, rngs::StdRng};

fn main() {
    let mut rng = StdRng::seed_from_u64(1);
    let pcreds = Protocol::<UovBackend<Small>>::setup(b"probe").unwrap();
    let helper = pcreds.helper_keygen(Policy::threshold(1).unwrap(), &mut rng);
    let hvk = pcreds.helper_key(helper.key().vk()).unwrap();
    let user = pcreds.register(&hvk, &mut rng).unwrap();
    let request = pcreds
        .request_attestation(&hvk, &user, b"s", b"c", &mut rng)
        .unwrap();
    for _ in 0..3 {
        let t = Instant::now();
        pcreds
            .receive_attestation_request(&hvk, &request, b"s", b"c")
            .unwrap();
        eprintln!("receive_attestation_request: {:?}", t.elapsed());
    }
}
