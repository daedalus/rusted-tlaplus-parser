//! Diagnostics produced while loading and checking a specification.
use crate::ast::Span;
use std::fmt::{self, Display, Formatter};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Severity {
    Warning,
    Error,
}

/// What went wrong. [`Code::sany`] gives the number SANY reports for the same problem.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Code {
    Syntax,
    ModuleNotFound,
    /// `BY MODULE M` where `M` is not part of the specification.
    ModuleNotImported,
    ModuleNameMismatch,
    CircularDependency,
    ModuleRedefined,
    UndefinedSymbol,
    SymbolRedefined,
    BuiltinRedefined,
    IncompleteName,
    WrongArgumentCount,
    /// `F(1)` where the parameter must be an operator.
    OperatorRequired,
    OperatorArgumentArity,
    LambdaArity,
    LambdaAsExpression,
    OperatorAsExpression,
    /// `x!1` where `x` is a variable, parameter, ...
    NoSubexpressions,
    /// `F!1!2` where the selected expression does not have such a part, or where that part
    /// cannot be used.
    InvalidSelector,
    /// `F!lab` where `F` has no label `lab`.
    NoSuchLabel,
    LabelArgumentCount,
    /// The arguments in `F(1)!lab(2)` do not match the parameters and bound variables passed.
    SelectorArgumentCount,
    /// A label must have exactly the variables bound inside its definition as parameters.
    LabelRepeatedParameter,
    LabelMissingParameter,
    LabelExtraParameter,
    LabelOutsideDefinition,
    LabelUnderNestedNew,
    LabelInExcept,
    DuplicateLabel,
    ExtendsConflict,
    /// Two imported definitions share a name; the first one is used.
    AmbiguousName,
    MissingSubstitution,
    DuplicateSubstitution,
    IllegalSubstitutionTarget,
    SubstitutionArity,
    FunctionArgumentCount,
    AtOutsideExcept,
    DuplicateField,
    RecursiveUndefined,
    RecursiveArity,
    RecursiveWrongLevel,
    IllegalInRecursiveSection,
    NamedImplicitStep,
    /// A step such as `<1>1 PICK ...` used as an expression.
    StepAsExpression,
    /// A `DEFINE`, `USE` or `HIDE` step used as a fact, or another step after `DEF`.
    StepAsFact,
    /// A theorem or step stating an `ASSUME`/`PROVE` used as an expression.
    AssumeProveAsExpression,
    IllegalHideFact,
    /// An argument has a higher level than the operator allows, as in `(x')'`.
    ArgumentLevel,
    AssumptionNotConstant,
    /// `INSTANCE M WITH F <- Op` where `Op(e)` depends on more than the value of `e`.
    NonLeibnizSubstitution,
    /// The level of an expression in `WITH` is too high.
    SubstitutionLevel,
    /// The module applies the operator to something of too high a level.
    SubstitutedOperatorLevel,
    /// The same, for an argument that is itself substituted.
    SubstitutionCoparameterLevel,
    /// An operator argument is applied to something of too high a level.
    OperatorParameterLevel,
    /// The same, for something that is itself an argument.
    OperatorCoparameterLevel,
    RecursivePrimesParameter,
    /// `[]A` where `A` is an action not of the form `[A]_v`.
    AlwaysAction,
    /// `<>A` where `A` is an action not of the form `<<A>>_v`.
    EventuallyAction,
    LeadsToAction,
    MixedActionTemporal,
    /// A quantified temporal formula with a bound that is an action.
    ActionBound,
    TemporalBound,
    /// A `TAKE`, `WITNESS` or `HAVE` that is not constant in the proof of a temporal formula.
    TemporalGoalStep,
    TemporalGoalCase,
    TemporalPickBound,
    TemporalNewBound,
}

impl Code {
    pub fn severity(self) -> Severity {
        if self == Code::AmbiguousName {
            Severity::Warning
        } else {
            Severity::Error
        }
    }

    /// SANY's `ErrorCode` for this problem, where it has a specific one.
    pub fn sany(self) -> Option<u16> {
        use Code::*;
        Some(match self {
            Syntax | OperatorAsExpression | StepAsFact => return None,
            NoSuchLabel | SelectorArgumentCount => 4004,
            NoSubexpressions | InvalidSelector | ModuleNotImported => 4005,
            UndefinedSymbol => 4200,
            SymbolRedefined => 4201,
            BuiltinRedefined => 4202,
            IncompleteName => 4203,
            WrongArgumentCount => 4204,
            ModuleNotFound => 4220,
            ModuleNameMismatch => 4221,
            CircularDependency => 4222,
            ModuleRedefined => 4223,
            ExtendsConflict => 4224,
            MissingSubstitution => 4240,
            DuplicateSubstitution => 4241,
            IllegalSubstitutionTarget => 4242,
            SubstitutionArity => 4243,
            FunctionArgumentCount => 4260,
            AtOutsideExcept => 4261,
            DuplicateField => 4262,
            OperatorRequired => 4270,
            OperatorArgumentArity => 4271,
            LambdaArity => 4274,
            LambdaAsExpression => 4275,
            RecursiveUndefined => 4291,
            RecursiveArity => 4292,
            RecursiveWrongLevel => 4293,
            IllegalInRecursiveSection => 4294,
            LabelRepeatedParameter => 4330,
            LabelMissingParameter => 4331,
            LabelExtraParameter => 4332,
            LabelOutsideDefinition => 4333,
            LabelUnderNestedNew => 4334,
            LabelInExcept => 4335,
            DuplicateLabel => 4336,
            LabelArgumentCount => 4337,
            NamedImplicitStep => 4350,
            StepAsExpression => 4351,
            AssumeProveAsExpression => 4355,
            IllegalHideFact => 4357,
            ArgumentLevel => 4205,
            AssumptionNotConstant => 4206,
            NonLeibnizSubstitution => 4244,
            SubstitutionLevel => 4245,
            SubstitutedOperatorLevel => 4246,
            SubstitutionCoparameterLevel => 4247,
            OperatorParameterLevel => 4272,
            OperatorCoparameterLevel => 4273,
            RecursivePrimesParameter => 4290,
            AlwaysAction => 4310,
            EventuallyAction => 4311,
            LeadsToAction => 4312,
            MixedActionTemporal => 4313,
            ActionBound => 4314,
            TemporalBound => 4315,
            TemporalGoalStep => 4352,
            TemporalGoalCase => 4353,
            TemporalPickBound => 4354,
            TemporalNewBound => 4356,
            AmbiguousName => 4800,
        })
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Diagnostic {
    pub code: Code,
    pub message: String,
    /// The file as given to the loader (a path, or `<Name>` for embedded and in-memory modules).
    pub path: String,
    /// `None` when the problem is not at a particular place, e.g. an unreadable root file.
    pub span: Option<Span>,
}

impl Diagnostic {
    pub fn is_error(&self) -> bool {
        self.code.severity() == Severity::Error
    }
}

impl Display for Diagnostic {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}:", self.path)?;
        if let Some(s) = self.span {
            write!(f, "{}:", s.start)?;
        }
        let severity = if self.is_error() { "error" } else { "warning" };
        write!(f, " {severity}: {}", self.message)
    }
}

impl std::error::Error for Diagnostic {}
