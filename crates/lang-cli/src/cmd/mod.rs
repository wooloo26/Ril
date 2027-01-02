pub(crate) mod check;
pub(crate) mod compile;
pub(crate) mod doc;
pub(crate) mod fix;
pub(crate) mod fmt;
pub(crate) mod help;
pub(crate) mod inspect;
pub(crate) mod lint;
pub(crate) mod target;
pub(crate) mod test;

const NO_ATOMS: &str = lang_source::target::NoProfile::CLI_ATOMS_CSV;
const TARGET_VALUES: &str = lang_source::target::CompileTarget::CLI_VALUE_NAME;
